import Quic.Connection.Engine.Types
import Quic.Connection.Engine.Ids
import Quic.Connection.Engine.Close
import Quic.Connection.Engine.Packet
import Quic.Connection.Engine.Streams

/-!
# Connection-engine handshake driving

This module drives the pure `Quic.Handshake` session over the delivered `Quic.Tls` binding:
mapping handshake events through `Tls.processEvents`, installing derived Handshake and 1-RTT
packet keys per local direction, queueing CRYPTO output chunks, and flushing queued chunks
through `State.assembleDatagram` at each level's CRYPTO send offset. Newly contiguous CRYPTO
receive bytes are fed once per level in Initial, Handshake, Application order with the matching
TLS phase; 0-RTT phases remain refused by the binding.

Completion data is validated with `decodePeerTransportParameters` (inside `Tls.processEvents`)
and role-aware `validateTransportParameters` using the peer's Initial Source Connection ID,
the client's original Destination Connection ID, and any Retry Source Connection ID, with ALPN
checked by `Tls.processEvents`. Accepted peer transport parameters also update the stream
table's peer-granted send credit, per-stream send limits, and connection send limit, and set
the local connection-ID manager's active limit to the peer's advertised
`active_connection_id_limit` (fallback 2), which bounds locally issued connection IDs.
Transport-parameter, TLS, alert, and ALPN refusals map to QUIC close codes
(`transportParameterCloseCode`, `Tls.closeErrorCode`) and close the connection state with
`CloseSource.transportError`. Accepted completion also refreshes the negotiated idle deadline
from the peer transport parameters. The server confirms the handshake on completion and queues
a `HANDSHAKE_DONE` frame in the application space when 1-RTT send keys are available; the
client confirms on receipt of `HANDSHAKE_DONE`.

`abortHandshakeSession` reports a handshake-abort refusal as `ConnectionError.handshake` so
close paths surface it instead of silently dropping the session cleanup. When a
handshake-processing failure closes the connection, a successful abort keeps the aborted
session; an abort refusal falls back to closing with the original failure's mapped close code
and clears the session.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Map an endpoint role to the TLS handshake role. -/
def handshakeRoleOf : Endpoint → HandshakeRole
  | .client => .client
  | .server => .server

/-- Map an endpoint to its packet-protection send direction. -/
def directionOfEndpoint : Endpoint → Direction
  | .client => .client
  | .server => .server

/-- The TLS binding configuration for a connection configuration. -/
def tlsConfigOf (config : Config) : TlsConfig :=
  { role := handshakeRoleOf config.role
    localTransportParameters := config.localTransportParameters
    offeredCipherSuites := config.offeredCipherSuites
    alpnProtocols := config.alpnProtocols }

/-- A refusable handshake-processing event outcome. -/
inductive HandshakeFailure where
  | tls (cause : TlsError)
  | transportParameter (cause : TransportParameterError)
  deriving Repr, DecidableEq, BEq

/-- QUIC close code for any transport-parameter validation refusal
(`TRANSPORT_PARAMETER_ERROR`, RFC 9000 §20.1). -/
def transportParameterCloseCode (_ : TransportParameterError) : Nat := 0x08

/-- QUIC close code for a handshake-processing refusal. -/
def HandshakeFailure.closeCode : HandshakeFailure → Nat
  | .tls e => closeErrorCode e
  | .transportParameter e => transportParameterCloseCode e

/-- Map a handshake-processing refusal to the connection-engine error returned by `create`
before a connection exists. -/
def HandshakeFailure.toConnectionError : HandshakeFailure → ConnectionError
  | .tls e => .tls e
  | .transportParameter e => .transportParameter e

/-- Install one derived traffic key at its encryption level. A secret whose direction matches
the local endpoint seeds the send state; the opposite direction seeds the receive key. -/
def installInstalledKey {S : Type} (st : State S) (installed : InstalledKeys) : State S :=
  let localDir := directionOfEndpoint st.config.role
  let lk := st.keys.get installed.level
  let lk' :=
    if installed.direction == localDir then
      { lk with send := some (PacketSendState.init installed.keys) }
    else
      { lk with receive := some installed.keys }
  { st with keys := st.keys.setAt installed.level lk' }

/-- Install every derived traffic key of a TLS result in order. -/
def installInstalledKeys {S : Type} (st : State S) (keys : List InstalledKeys) : State S :=
  keys.foldl installInstalledKey st

/-- Append non-empty CRYPTO output chunks to the pending send queue in emission order. -/
def enqueueCryptoWrites {S : Type} (st : State S) (writes : List CryptoWrite) : State S :=
  let pending :=
    writes.filterMap (fun w =>
      if w.data = [] then none else some (w.level, w.data))
  { st with pendingCrypto := st.pendingCrypto ++ pending }

/-- Transport-parameter validation context derived from the local role and tracked handshake
connection IDs. -/
def peerTransportParameterContext {S : Type} (st : State S) : TransportParameterContext :=
  match st.config.role with
  | .client =>
      TransportParameterContext.forClient st.peerInitialScid st.originalDcid st.retrySourceCid
  | .server =>
      TransportParameterContext.forServer st.peerInitialScid

/-- Fold a list of handshake events through `Tls.processEvents`, install returned keys, queue
outgoing CRYPTO chunks, and on completion validate the peer transport parameters and advance
the handshake/connection status. -/
def foldHandshakeEvents {S : Type} (prim : CryptoPrimitives) (tlsConfig : TlsConfig)
    (st : State S) (events : List HandshakeEvent) : Except HandshakeFailure (State S) :=
  match processEvents tlsConfig prim events with
  | .error e => .error (.tls e)
  | .ok result =>
      let st1 := installInstalledKeys st result.keys
      let st2 := enqueueCryptoWrites st1 result.crypto
      if result.complete then
        match result.peerTransportParameters with
        | none => .error (.tls .missingTransportParametersExtension)
        | some tp =>
            match validateTransportParameters (peerTransportParameterContext st2) tp with
            | .error e => .error (.transportParameter e)
            | .ok tp' =>
                let confirmed :=
                  match st2.config.role with
                  | .server => true
                  | .client => st2.handshakeConfirmed
                let status' :=
                  if st2.status == .handshaking then .established else st2.status
                let stWithLimit := applyPeerActiveConnectionIdLimit st2 tp'
                let stCompleted : State S :=
                  { stWithLimit with
                      peerTransportParameters := some tp'
                      selectedAlpn := result.selectedAlpn
                      handshakeComplete := true
                      handshakeConfirmed := confirmed
                      status := status'
                      streams := StreamTable.applyPeerTransportParameters st2.streams tp'
                      keyUpdate :=
                        { st2.keyUpdate with
                            confirmed := st2.keyUpdate.confirmed || confirmed } }
                let stWithIdle := State.refreshIdleDeadline stCompleted
                let stWithDone : State S :=
                  if st2.config.role == .server && !st2.handshakeComplete &&
                      st2.keys.oneRtt.send.isSome &&
                      !st2.applicationSpace.discarded then
                    let sp := stWithIdle.applicationSpace
                    { stWithIdle with
                        applicationSpace :=
                          { sp with
                              retransmitFrames := sp.retransmitFrames ++ [.handshakeDone] } }
                  else stWithIdle
                .ok stWithDone
      else
        .ok st2

/-- Collect events queued in the handshake session without new input. -/
def drainHandshakeSession {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (st : State S) : Except HandshakeFailure (State S) :=
  match st.session with
  | none => .ok st
  | some s =>
      match handshake.drain s with
      | .error e => .error (.tls (.handshake e))
      | .ok (s', events) =>
          foldHandshakeEvents prim tlsConfig { st with session := some s' } events

/-- Feed one phase's newly contiguous CRYPTO bytes to the handshake session, fold its events,
and drain trailing events. -/
def feedHandshakeSession {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (st : State S) (phase : TlsPhase) (data : Bytes) :
    Except HandshakeFailure (State S) :=
  match st.session with
  | none => .ok st
  | some s =>
      match handshake.feed s phase data with
      | .error e => .error (.tls (.handshake e))
      | .ok (s', events) =>
          match foldHandshakeEvents prim tlsConfig { st with session := some s' } events with
          | .error f => .error f
          | .ok st' => drainHandshakeSession prim handshake tlsConfig st'

/-- The CRYPTO receive offset already fed to the handshake session for a packet-number space. -/
def cryptoFedOffset {S : Type} (st : State S) (space : PacketNumberSpace) : Nat :=
  match space with
  | .initial => st.initialCryptoFed
  | .handshake => st.handshakeCryptoFed
  | .application => st.applicationCryptoFed

/-- Record the CRYPTO receive offset fed to the handshake session for a packet-number space. -/
def withCryptoFedOffset {S : Type} (st : State S) (space : PacketNumberSpace) (n : Nat) :
    State S :=
  match space with
  | .initial => { st with initialCryptoFed := n }
  | .handshake => { st with handshakeCryptoFed := n }
  | .application => { st with applicationCryptoFed := n }

/-- The newly contiguous CRYPTO bytes of a receive buffer beyond an already-fed offset. -/
def newlyContiguousCrypto (d : RecvData) (fed : Nat) : Bytes :=
  if d.contiguous > fed then
    ((StreamTable.contiguousBytes d).drop fed).take (d.contiguous - fed)
  else []

/-- Feed the newly contiguous CRYPTO prefix of one packet-number space to the handshake session
at the matching TLS phase and advance the fed offset. -/
def feedSpaceCrypto {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (st : State S) (space : PacketNumberSpace) (phase : TlsPhase) :
    Except HandshakeFailure (State S) :=
  let sp := st.packetSpace space
  let fed := cryptoFedOffset st space
  let fresh := newlyContiguousCrypto sp.cryptoRecv fed
  if fresh = [] then
    .ok st
  else
    match feedHandshakeSession prim handshake tlsConfig st phase fresh with
    | .error f => .error f
    | .ok st' => .ok (withCryptoFedOffset st' space sp.cryptoRecv.contiguous)

/-- Feed all newly contiguous CRYPTO bytes in Initial (`plaintext`), Handshake (`handshake`),
then Application (`application`) order. -/
def driveHandshakeLevels {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (st : State S) : Except HandshakeFailure (State S) :=
  match feedSpaceCrypto prim handshake tlsConfig st .initial .plaintext with
  | .error f => .error f
  | .ok st1 =>
      match feedSpaceCrypto prim handshake tlsConfig st1 .handshake .handshake with
      | .error f => .error f
      | .ok st2 =>
          feedSpaceCrypto prim handshake tlsConfig st2 .application .application

/-- The packet-number space whose packet-number and key state carries an encryption level's
CRYPTO stream; 0-RTT has no CRYPTO stream. -/
def spaceOfCryptoLevel : EncryptionLevel → Option PacketNumberSpace
  | .initial => some .initial
  | .handshake => some .handshake
  | .oneRtt => some .application
  | .zeroRtt => none

/-- Flush queued CRYPTO chunks in order, assembling one protected datagram per chunk through
`State.assembleDatagram` at the space's CRYPTO send offset. A chunk whose level has no send key
yet stops the flush and remains queued; chunks for discarded levels are dropped from the queue.
A chunk whose in-flight send is blocked by the congestion window is held with the remaining queue
retained and earlier flushed chunks kept in the result. A chunk refused by the anti-amplification
limit is moved into the withheld-send queue without consuming its send offset, packet number, or
key state; remaining queued chunks wait behind it. Initial CRYPTO chunks that are emitted or
withheld are recorded in the state's `initialCryptoData` for a later Retry resend. -/
def flushCryptoQueue {S : Type} (prim : CryptoPrimitives) (st : State S)
    (queue : List (EncryptionLevel × Bytes)) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  match queue with
  | [] => .ok ({ st with pendingCrypto := [] }, actions)
  | (level, data) :: rest =>
      match spaceOfCryptoLevel level with
      | none => .error .unsupportedFeature
      | some space =>
          let lk := st.keys.get level
          let sp := st.packetSpace space
          if lk.discarded || sp.discarded then
            flushCryptoQueue prim st rest actions
          else if !st.heldSends.isEmpty then
            .ok ({ st with pendingCrypto := queue }, actions)
          else
            match lk.send with
            | none => .ok ({ st with pendingCrypto := queue }, actions)
            | some _ =>
                if h : sp.cryptoSendOffset < 2 ^ 62 then
                  let frame : Frame := .crypto ⟨sp.cryptoSendOffset, h⟩ data
                  match State.assembleDatagramBlocked prim st space [frame] with
                  | .error e => .error e
                  | .ok (.error .congestion) =>
                      .ok ({ st with pendingCrypto := queue }, actions)
                  | .ok (.error .antiAmplification) =>
                      let held : HeldSend :=
                        { space := space
                          frames := [frame]
                          cryptoLevel := some level
                          cryptoLength := data.length }
                      let heldState : State S :=
                        { st with
                            pendingCrypto := rest
                            heldSends := st.heldSends ++ [held] }
                      .ok (State.noteInitialCrypto heldState level data, actions)
                  | .ok (.ok (st', datagram)) =>
                      let sp' := st'.packetSpace space
                      let advanced :=
                        st'.withPacketSpace space
                          { sp' with cryptoSendOffset := sp.cryptoSendOffset + data.length }
                      let st'' := State.noteInitialCrypto advanced level data
                      flushCryptoQueue prim st'' rest (actions ++ [.sendDatagram datagram])
                else
                  .error (.stream .offsetOutOfRange)

/-- Flush all queued CRYPTO chunks into datagram actions. -/
def flushPendingCrypto {S : Type} (prim : CryptoPrimitives) (st : State S) :
    Except ConnectionError (State S × List Action) :=
  flushCryptoQueue prim st st.pendingCrypto []

/-- Apply a received `HANDSHAKE_DONE` frame. A client marks the handshake confirmed; a server
refuses receipt as an invalid state. -/
def applyHandshakeDone {S : Type} (st : State S) : Except ConnectionError (State S) :=
  match st.config.role with
  | .server => .error .invalidState
  | .client =>
      .ok
        { st with
            handshakeConfirmed := true
            keyUpdate := { st.keyUpdate with confirmed := true } }

/-- Abort the handshake session when a connection-level close is recorded; the abort
operation's outgoing events are not transmitted on a closed connection. A successful abort keeps
the updated session, and an abort refusal is returned as `ConnectionError.handshake` with no
state returned. -/
def abortHandshakeSession {S : Type} (handshake : Handshake S) (st : State S) :
    Except ConnectionError (State S) :=
  match st.session with
  | none => .ok st
  | some s =>
      match handshake.abort s with
      | .ok (s', _) => .ok { st with session := some s' }
      | .error e => .error (.handshake e)

/-- Close a connection state with a mapped error code and transport-error source. -/
def closeWithCode {S : Type} (st : State S) (code : Nat) : State S :=
  State.enterClosed st
    { errorCode := code
      frameType := none
      reason := []
      source := .transportError }

/-- Abort the handshake session and close the connection with a handshake-processing failure's
mapped close code. A successful abort keeps the aborted session; an abort refusal falls back to
closing with the original failure's close code and clears the session. -/
def closeOnHandshakeFailure {S : Type} (handshake : Handshake S) (st : State S)
    (failure : HandshakeFailure) : State S :=
  match abortHandshakeSession handshake st with
  | .ok stAborted => closeWithCode stAborted failure.closeCode
  | .error _ => closeWithCode { st with session := none } failure.closeCode

end Engine
end Connection
end Quic
