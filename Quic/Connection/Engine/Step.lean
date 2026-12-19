import Quic.Connection.Engine.Close
import Quic.Connection.Engine.Packet
import Quic.Connection.Engine.Handshake
import Quic.Connection.Engine.Ids
import Quic.Connection.Engine.Recovery
import Quic.Connection.Engine.Streams

/-!
# Connection-engine construction and step dispatch

`create` validates the configuration, derives the Initial packet-protection keys, installs the
local Initial connection ID with the default active limit 2, constructs the three packet-number
spaces, key table, and stream
table, starts the pure `Quic.Handshake` session with the local transport parameters, cipher
suites, and ALPN offers encoded through `Quic.Tls.makeHandshakeConfig`, folds start and drain
events through `Tls.processEvents`, and flushes queued CRYPTO output into protected datagrams
(a client's Initial flight is emitted as datagram actions). A client's packet-number spaces
start with peer address validation incomplete for recovery-PTO reset rules.

`step` absorbs datagrams and timer expiries. Received datagrams are parsed packet by packet so a
packet that installs new traffic keys makes the following coalesced packet decryptable; each
packet updates ACK ranges, reassembles CRYPTO, applies CRYPTO, ACK, ACK_ECN, HANDSHAKE_DONE,
NEW_CONNECTION_ID, RETIRE_CONNECTION_ID, and stream and flow-control frames (STREAM,
RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA, MAX_STREAMS, DATA_BLOCKED,
STREAM_DATA_BLOCKED, STREAMS_BLOCKED), runs per-space recovery on received ACKs with the peer's
ACK delay exponent, and then newly contiguous CRYPTO bytes are fed once per level to the
handshake session with the matching TLS phase. Keys are installed, transport parameters and
ALPN are validated on completion (applying the peer's stream and flow limits to the stream
table), peer ACK-delay parameters are applied to the spaces, and CRYPTO responses, requeued
lost frames, stream response frames, and an ACK frame for each space that received an
ack-eliciting packet are assembled into datagram actions for that explicit time. Stream actions
from received frames are delivered before those datagram actions.

Before frame dispatch, each frame is checked against the RFC 9000 §12.4 packet-space table:
application-space-only frames (STREAM, RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA,
MAX_STREAMS, DATA_BLOCKED, STREAM_DATA_BLOCKED, STREAMS_BLOCKED, NEW_CONNECTION_ID,
RETIRE_CONNECTION_ID, CONNECTION_CLOSE with the application error code, and HANDSHAKE_DONE) are
refused with `.codec .invalidFrame` when they arrive in an Initial or Handshake packet, leaving
state and actions unchanged and running no handler. PADDING, PING, ACK, ACK_ECN, CRYPTO, and
CONNECTION_CLOSE are permitted in all three spaces, so automatic ACK emission and CRYPTO
handshake processing are unchanged for legal packets. Frame decode errors retain precedence
over the space refusal, and the §14.1 short-Initial discard occurs before frame application.

Stream events are handled in the application packet-number space: opening a local stream and
accepting a queued peer stream yield a `streamAccepted` action; writes, finishes, resets, and
stop-sending requests assemble STREAM, RESET_STREAM, or STOP_SENDING frames and refuse without
changing state when 1-RTT send keys are unavailable or the congestion window blocks the send;
reads deliver `streamData` actions and, for consumed bytes, always advance receive flow credit
and queue the `MAX_STREAM_DATA` and `MAX_DATA` updates in the pending credit queue. Open-state
steps then flush queued credit frames into an application-space datagram when 1-RTT send keys
are usable and the congestion window admits it; a blocked or keyless send retains the queued
frames for a later open-state step. Stream events for absent streams refuse with `streamNotFound`;
other stream and flow-control refusals map to `ConnectionError.stream`.
A timer expiry runs loss or PTO handling for spaces whose recovery deadline elapsed, resends
requeued frames or a PING probe, and returns the next timer deadline as an `armTimer` action.
A datagram shorter than 1200 bytes that carries an Initial packet is discarded once it decodes
successfully, for both client and server roles, per RFC 9000 §14.1; decode refusals take
precedence over the discard. TLS, ALPN, and transport-parameter failures close the connection
with their mapped QUIC close codes. Before peer address validation, server datagrams that
exceed the anti-amplification budget are withheld in send order and released as received bytes
or a valid Handshake packet raise the limit; a received Handshake packet marks the server's
peer address validated. Local transport and application close requests record `CloseInfo`,
clear pending work, enter closing, and send or withhold the corresponding close frame; received
close frames transition to closed with a `connectionClosed` action. A handshake-abort refusal on
a local close, an open-state peer close, a closing-state peer close, or an idle timeout returns
`ConnectionError.handshake` with no returned state or actions; a handshake-processing failure
closes with its mapped close code and clears the session when abort fails. While closing,
explicit timers retransmit the close frame before the drain deadline and otherwise finish the
close; closed connections absorb datagrams and timer expiries silently and refuse application
requests with `connectionClosed`. The idle deadline restarts on successful packet receipt and
ack-eliciting sends, and an explicit timer expiry past it closes the connection with
`CloseSource.idleTimeout`.

`create` initializes the local connection-ID manager with the RFC 9000 §18.2 default active
limit 2 regardless of the local `active_connection_id_limit`, so local issuance is bounded by
the peer's negotiated limit (installed when peer transport parameters are accepted) while the
local parameter continues to bound active peer connection IDs.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Map a TLS configuration refusal at construction time to a connection-engine error. -/
def createTlsConfigError : TlsError → ConnectionError
  | .localTransportParametersInvalid e => .transportParameter (.structurallyInvalid e)
  | e => .tls e

/-- The peer's ACK delay exponent from its transport parameters, defaulting to 3 when the
peer parameters or the parameter are absent. -/
def peerAckDelayExponent {S : Type} (st : State S) : Nat :=
  match st.peerTransportParameters with
  | some tp =>
      match tp.ackDelayExponent with
      | some v => v.value
      | none => 3
  | none => 3

/-- Apply the peer's ACK delay exponent and maximum ACK delay to every packet-number space's
recovery state once the peer transport parameters are known. -/
def refreshRecoveryForPeerParams {S : Type} (st : State S) : State S :=
  match st.peerTransportParameters with
  | none => st
  | some tp =>
      let exp :=
        match tp.ackDelayExponent with
        | some v => v.value
        | none => 3
      let maxAckDelay : Time :=
        match tp.maxAckDelay with
        | some v => v.value * 1_000_000
        | none => 25_000_000
      let upd (sp : PacketSpace) : PacketSpace :=
        { sp with
            recovery :=
              { sp.recovery with ackDelayExponent := exp, maxAckDelay := maxAckDelay } }
      { st with
          initialSpace := upd st.initialSpace
          handshakeSpace := upd st.handshakeSpace
          applicationSpace := upd st.applicationSpace }

/-- Mark peer address validation complete for recovery PTO reset rules in every space. -/
def markPeerAddressValidated {S : Type} (st : State S) : State S :=
  let upd (sp : PacketSpace) : PacketSpace :=
    { sp with recovery := { sp.recovery with peerCompletedAddressValidation := true } }
  { st with
      initialSpace := upd st.initialSpace
      handshakeSpace := upd st.handshakeSpace
      applicationSpace := upd st.applicationSpace }

/-- Release withheld datagrams in send order while the anti-amplification budget and
congestion window admit them; the first blocked entry and everything after it stay queued. -/
def releaseHeldList {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (queue : List HeldSend) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  match queue with
  | [] => .ok ({ st with heldSends := [] }, actions)
  | head :: rest =>
      if st.status = .closed then
        .ok ({ st with heldSends := [] }, actions)
      else
        let sp := st.packetSpace head.space
        let lk := st.keys.get head.space.sendLevel
        if sp.discarded || lk.discarded then
          releaseHeldList prim now st rest actions
        else
          match lk.send with
          | none => .ok ({ st with heldSends := head :: rest }, actions)
          | some _ =>
              match State.assembleDatagram prim
                  { st with currentTime := now } head.space head.frames with
              | .error .invalidState =>
                  .ok ({ st with heldSends := head :: rest }, actions)
              | .error e => .error e
              | .ok (st', datagram) =>
                  let st'' :=
                    match head.cryptoLevel with
                    | none => st'
                    | some _ =>
                        let sp' := st'.packetSpace head.space
                        st'.withPacketSpace head.space
                          { sp' with
                              cryptoSendOffset := sp'.cryptoSendOffset + head.cryptoLength }
                  releaseHeldList prim now st'' rest (actions ++ [.sendDatagram datagram])

/-- Release withheld datagrams at explicit time `now`, stopping at the first datagram that
still exceeds the anti-amplification budget or congestion window. -/
def releaseHeldSends {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) : Except ConnectionError (State S × List Action) :=
  match st.heldSends with
  | [] => .ok (st, actions)
  | queue => releaseHeldList prim now st queue actions

/-- Requeue and send any pending retransmission frames of `space` at explicit time `now`.
Discarded spaces drop their queued frames; a space without a send key keeps them queued; an
in-flight send whose exact wire size does not fit the congestion window keeps them queued and
leaves the state unchanged. Frames refused by the anti-amplification limit move into the
withheld-send queue without consuming packet number, key, recovery, or sent-frame state. -/
def flushRetransmitSpace {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (space : PacketNumberSpace) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  let sp := st.packetSpace space
  if sp.retransmitFrames.isEmpty then
    .ok (st, actions)
  else if st.status = .closed then
    .ok (st, actions)
  else if !st.heldSends.isEmpty then
    .ok (st, actions)
  else if sp.discarded then
    .ok (st.withPacketSpace space { sp with retransmitFrames := [] }, actions)
  else
    let level := space.sendLevel
    let lk := st.keys.get level
    if lk.discarded then
      .ok (st.withPacketSpace space { sp with retransmitFrames := [] }, actions)
    else
      match lk.send with
      | none => .ok (st, actions)
      | some _ =>
          let frames := sp.retransmitFrames
          match State.assembleDatagramBlocked prim { st with currentTime := now } space frames with
          | .error e => .error e
          | .ok (.error .congestion) => .ok (st, actions)
          | .ok (.error .antiAmplification) =>
              let held : HeldSend := { space := space, frames := frames }
              let stQ := st.withPacketSpace space { sp with retransmitFrames := [] }
              .ok ({ stQ with heldSends := stQ.heldSends ++ [held] }, actions)
          | .ok (.ok (st', datagram)) =>
              let sp' := st'.packetSpace space
              let st'' := st'.withPacketSpace space { sp' with retransmitFrames := [] }
              .ok (st'', actions ++ [.sendDatagram datagram])

/-- Flush pending retransmission frames across the three packet-number spaces in order. -/
def flushAllRetransmits {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) : Except ConnectionError (State S × List Action) :=
  match flushRetransmitSpace prim now st .initial actions with
  | .error e => .error e
  | .ok (st1, acts1) =>
      match flushRetransmitSpace prim now st1 .handshake acts1 with
      | .error e => .error e
      | .ok (st2, acts2) => flushRetransmitSpace prim now st2 .application acts2

/-- After a receive step, release withheld datagrams permitted by the new budget or peer
address validation, then flush any queued CRYPTO or retransmission output that was waiting
behind them. -/
def drainAfterReceive {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) : Except ConnectionError (State S × List Action) :=
  if st.status = .closed then
    .ok (st, actions)
  else
    match releaseHeldSends prim now st actions with
    | .error e => .error e
    | .ok (st1, acts1) =>
        if !st1.heldSends.isEmpty then
          .ok (st1, acts1)
        else
          match flushCryptoQueue prim st1 st1.pendingCrypto acts1 with
          | .error e => .error e
          | .ok (st2, acts2) =>
              match flushAllRetransmits prim now st2 acts2 with
              | .error e => .error e
              | .ok (st3, acts3) => releaseHeldSends prim now st3 acts3

/-- Validate configuration connection-ID lengths and structural transport parameters, then build
the initial connection state and start the handshake session. -/
def create {S : Type} (config : Config) (prim : CryptoPrimitives)
    (handshake : Handshake S) : Except ConnectionError (State S × List Action) :=
  if config.initialDcid.length > 20 || config.localInitialScid.length > 20
      || config.originalDcid.length > 20
      || (match config.retrySourceCid with | some cid => cid.length > 20 | none => false) then
    .error .invalidConfiguration
  else if config.maxDatagramSize < 1200 then
    .error .invalidConfiguration
  else if (forbiddenValueError config.localTransportParameters).isSome then
    .error .invalidConfiguration
  else
    match encodeTransportParameters config.localTransportParameters with
    | .error e => .error (.transportParameter (.structurallyInvalid e))
    | .ok _ =>
        match ConnectionIds.issue (ConnectionIds.empty 2) config.localInitialScid
            config.localResetToken with
        | .error e => .error (.connectionId e)
        | .ok (_, localIds) =>
            match KeyTable.withInitialKeys prim config.initialDcid config.role with
            | .error e => .error e
            | .ok keys =>
                let maxAckDelayMs :=
                  match config.localTransportParameters.maxAckDelay with
                  | some v => v.value
                  | none => 25
                let maxAckDelay := maxAckDelayMs * 1_000_000
                let ackDelayExponent :=
                  match config.localTransportParameters.ackDelayExponent with
                  | some v => v.value
                  | none => 3
                let spaceForRole (sp : PacketSpace) : PacketSpace :=
                  match config.role with
                  | .client =>
                      { sp with
                          recovery :=
                            { sp.recovery with peerCompletedAddressValidation := false } }
                  | .server => sp
                let initialSpace :=
                  spaceForRole
                    (PacketSpace.empty .initial config.maxDatagramSize maxAckDelay
                      ackDelayExponent)
                let handshakeSpace :=
                  spaceForRole
                    (PacketSpace.empty .handshake config.maxDatagramSize maxAckDelay
                      ackDelayExponent)
                let applicationSpace :=
                  spaceForRole
                    (PacketSpace.empty .application config.maxDatagramSize maxAckDelay
                      ackDelayExponent)
                let streams := StreamTable.empty config.role config.localTransportParameters
                let peerAddressValidated :=
                  match config.role with
                  | .client => true
                  | .server => false
                let baseState : State S :=
                  { config := config
                    status := .handshaking
                    localConnectionIds := localIds
                    peerConnectionIds := []
                    activeDcid := config.initialDcid
                    originalDcid := config.originalDcid
                    peerInitialScid := []
                    retrySourceCid := config.retrySourceCid
                    initialSpace := initialSpace
                    handshakeSpace := handshakeSpace
                    applicationSpace := applicationSpace
                    keys := keys
                    session := none
                    peerTransportParameters := none
                    selectedAlpn := none
                    handshakeComplete := false
                    handshakeConfirmed := false
                    streams := streams
                    bytesReceived := 0
                    bytesSent := 0
                    peerAddressValidated := peerAddressValidated
                    lastActivity := 0
                    idleDeadline :=
                      (negotiatedIdleTimeoutNs config.localTransportParameters none)
                    closeInfo := none
                    keyUpdate :=
                      { confirmed := false
                        updatesInitiated := 0
                        currentPhaseAcknowledged := false }
                    integrity := none }
                let tlsConfig := tlsConfigOf config
                match makeHandshakeConfig tlsConfig with
                | .error e => .error (createTlsConfigError e)
                | .ok handshakeConfig =>
                    match handshake.start handshakeConfig with
                    | .error e => .error (.handshake e)
                    | .ok (session, events) =>
                        let st0 := { baseState with session := some session }
                        match foldHandshakeEvents prim tlsConfig st0 events with
                        | .error f => .error f.toConnectionError
                        | .ok st1 =>
                            match drainHandshakeSession prim handshake tlsConfig st1 with
                            | .error f => .error f.toConnectionError
                            | .ok st2 =>
                                let st2r := refreshRecoveryForPeerParams st2
                                match flushPendingCrypto prim st2r with
                                | .error e => .error e
                                | .ok (stFlushed, acts) =>
                                    match flushAllRetransmits prim 0 stFlushed acts with
                                    | .error e => .error e
                                    | .ok result => .ok result

/-- Process a received ACK frame's fields for `space`: decode with the peer's ACK delay
exponent and run `PacketSpace.onAck` against the space's recovery state. -/
def applyReceivedAck {S : Type} (state : State S) (space : PacketNumberSpace) (now : Time)
    (largestAcked ackDelayRaw firstAckRange : Nat) (ranges : List (Nat × Nat)) :
    Except ConnectionError (State S) :=
  match decodeAck (peerAckDelayExponent state) largestAcked ackDelayRaw firstAckRange ranges with
  | .error e => .error (.recovery e)
  | .ok ack =>
      let sp := state.packetSpace space
      match PacketSpace.onAck sp now ack state.handshakeConfirmed with
      | .error e => .error (.recovery e)
      | .ok (sp', _outcome) => .ok (state.withPacketSpace space sp')

/-- Apply one received stream or flow-control frame to the stream table, queue any response
frames in the application packet-number space for sending, and append stream actions to the
state's pending stream actions for delivery when the packet finishes. -/
def applyStreamFrameToState {S : Type} (state : State S) (frame : Frame) :
    Except ConnectionError (State S) :=
  match StreamTable.receiveFrame state.streams frame with
  | .error e => .error (.stream e)
  | .ok (streams', outFrames, outActions) =>
      let st1 := { state with streams := streams' }
      let st2 :=
        if outFrames.isEmpty then
          st1
        else
          let sp := st1.applicationSpace
          st1.withPacketSpace .application
            { sp with retransmitFrames := sp.retransmitFrames ++ outFrames }
      .ok { st2 with
             pendingStreamActions := st2.pendingStreamActions ++ outActions }

/-- Refuse frames that RFC 9000 §12.4 permits only in 1-RTT (application-space) packets when they
appear in an Initial or Handshake packet, returning `.codec .invalidFrame` with no state or
action change. PADDING, PING, ACK, ACK_ECN, CRYPTO, and CONNECTION_CLOSE (0x1c) are permitted in
all three spaces, and the unhandled NEW_TOKEN, PATH_CHALLENGE, and PATH_RESPONSE frames keep
their existing `unsupportedFeature` refusal in every space. -/
private def frameSpaceRefusal (space : PacketNumberSpace) (frame : Frame) :
    Option ConnectionError :=
  match space with
  | .application => none
  | .initial | .handshake =>
      match frame with
      | .stream _ _ _ _ => some (.codec .invalidFrame)
      | .resetStream _ _ _ => some (.codec .invalidFrame)
      | .stopSending _ _ => some (.codec .invalidFrame)
      | .maxData _ => some (.codec .invalidFrame)
      | .maxStreamData _ _ => some (.codec .invalidFrame)
      | .maxStreams _ _ => some (.codec .invalidFrame)
      | .dataBlocked _ => some (.codec .invalidFrame)
      | .streamDataBlocked _ _ => some (.codec .invalidFrame)
      | .streamsBlocked _ _ => some (.codec .invalidFrame)
      | .newConnectionId _ _ _ _ => some (.codec .invalidFrame)
      | .retireConnectionId _ => some (.codec .invalidFrame)
      | .connectionCloseApp _ _ => some (.codec .invalidFrame)
      | .handshakeDone => some (.codec .invalidFrame)
      | _ => none

/-- Apply one received frame at explicit time `now`. Before dispatch, a frame is checked against
the RFC 9000 §12.4 packet-space table: application-space-only frames in an Initial or Handshake
packet are refused with `.codec .invalidFrame`, leaving the state unchanged and producing no
actions. PADDING and PING are accepted, CRYPTO data is reassembled into the space's receive
buffer, HANDSHAKE_DONE updates handshake confirmation, NEW_CONNECTION_ID and
RETIRE_CONNECTION_ID update peer/local connection-ID state with typed refusals, ACK and ACK_ECN
frames decode and advance per-space recovery, stream and flow-control frames update the stream
table (queueing response frames in the application space and stream actions for delivery), and
frames without an implemented handler are refused with `unsupportedFeature`. -/
def applyReceivedFrameAt {S : Type} (now : Time) (state : State S)
    (space : PacketNumberSpace) (frame : Frame) : Except ConnectionError (State S) :=
  match frameSpaceRefusal space frame with
  | some e => .error e
  | none =>
      match frame with
      | .padding => .ok state
      | .ping => .ok state
      | .crypto offset data =>
          let sp := state.packetSpace space
          match sp.cryptoRecv.receiveData offset.value data false with
          | .error e => .error (.stream e)
          | .ok recv' =>
              .ok (state.withPacketSpace space { sp with cryptoRecv := recv' })
      | .handshakeDone => applyHandshakeDone state
      | .newConnectionId sequenceNumber retirePriorTo cid resetToken =>
          applyNewConnectionIdFrame state sequenceNumber.value retirePriorTo.value cid resetToken
      | .retireConnectionId sequenceNumber =>
          applyRetireConnectionIdFrame state sequenceNumber.value
      | .ack largestAcked ackDelay firstAckRange ranges =>
          applyReceivedAck state space now largestAcked.value ackDelay.value firstAckRange.value
            (ranges.map (fun pair => (pair.1.value, pair.2.value)))
      | .ackEcn largestAcked ackDelay firstAckRange ranges _ect0 _ect1 _ecnCe =>
          applyReceivedAck state space now largestAcked.value ackDelay.value firstAckRange.value
            (ranges.map (fun pair => (pair.1.value, pair.2.value)))
      | .stream _ _ _ _ => applyStreamFrameToState state frame
      | .resetStream _ _ _ => applyStreamFrameToState state frame
      | .stopSending _ _ => applyStreamFrameToState state frame
      | .maxData _ => applyStreamFrameToState state frame
      | .maxStreamData _ _ => applyStreamFrameToState state frame
      | .maxStreams _ _ => applyStreamFrameToState state frame
      | .dataBlocked _ => applyStreamFrameToState state frame
      | .streamDataBlocked _ _ => applyStreamFrameToState state frame
      | .streamsBlocked _ _ => applyStreamFrameToState state frame
      | .connectionClose errorCode frameType reason =>
          let info : CloseInfo :=
            { errorCode := errorCode.value
              frameType := some frameType.value
              reason := reason
              source := .peer }
          let closed := State.enterClosed state info
          .ok { closed with pendingStreamActions := state.pendingStreamActions ++ [.connectionClosed info] }
      | .connectionCloseApp errorCode reason =>
          let info : CloseInfo :=
            { errorCode := errorCode.value
              frameType := none
              reason := reason
              source := .peer }
          let closed := State.enterClosed state info
          .ok { closed with pendingStreamActions := state.pendingStreamActions ++ [.connectionClosed info] }
      | _ => .error .unsupportedFeature

/-- Apply one received frame using the state's recorded current time as the ACK processing
time. -/
def applyReceivedFrame {S : Type} (state : State S) (space : PacketNumberSpace) (frame : Frame) :
    Except ConnectionError (State S) :=
  applyReceivedFrameAt state.currentTime state space frame

/-- Apply a list of received frames in order at explicit time `now`. -/
def applyReceivedFramesAt {S : Type} (now : Time) (state : State S) (space : PacketNumberSpace) :
    List Frame → Except ConnectionError (State S)
  | [] => .ok state
  | frame :: rest =>
      if state.status = .closed then
        .ok state
      else
        match applyReceivedFrameAt now state space frame with
        | .error e => .error e
        | .ok next => applyReceivedFramesAt now next space rest

/-- Apply a list of received frames in order using the state's recorded current time. -/
def applyReceivedFrames {S : Type} (state : State S) (space : PacketNumberSpace) :
    List Frame → Except ConnectionError (State S) :=
  applyReceivedFramesAt state.currentTime state space

/-- Record a decoded packet's reception: first-Initial peer connection-ID tracking, packet-number
ACK ranges, frame processing, and client peer-address-validation tracking for recovery. -/
def applyDecodedPacket {S : Type} (state : State S) (now : Time) (pkt : DecodedPacket) :
    Except ConnectionError (State S) :=
  let state0 :=
    match pkt.headerType with
    | some .initial =>
        if state.peerInitialScid = [] then
          { state with
            peerInitialScid := pkt.scid
            activeDcid := pkt.scid }
        else
          state
    | _ => state
  let sp := state0.packetSpace pkt.space
  let spAck := { sp with ack := AckRanges.receive sp.ack pkt.packetNumber now }
  let state1 := state0.withPacketSpace pkt.space spAck
  match applyReceivedFramesAt now state1 pkt.space pkt.frames with
  | .error e => .error e
  | .ok st' =>
      if st'.config.role == .client then
        if pkt.space == .handshake || st'.handshakeConfirmed then
          .ok (markPeerAddressValidated st')
        else
          .ok st'
      else if pkt.space == .handshake then
        let marked := markPeerAddressValidated st'
        .ok { marked with peerAddressValidated := true }
      else
        .ok st'

/-- Send `frames` in `space` at explicit time `now` through `State.assembleDatagram` when the
connection is open, the space and level are not discarded, and send keys exist. A send refused by
the anti-amplification limit is appended to the withheld-send queue in order without consuming
packet-number, key, recovery, or sent-frame state; an in-flight send whose exact wire size does
not fit the congestion window leaves the state and actions unchanged. -/
def sendFramesInSpace {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (space : PacketNumberSpace) (frames : List Frame) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  if st.status = .closed then
    .ok (st, actions)
  else
    let sp := st.packetSpace space
    if sp.discarded then
      .ok (st, actions)
    else
      let level := space.sendLevel
      let lk := st.keys.get level
      if lk.discarded then
        .ok (st, actions)
      else
        match lk.send with
        | none => .ok (st, actions)
        | some _ =>
            if !st.heldSends.isEmpty then
              let held : HeldSend := { space := space, frames := frames }
              .ok ({ st with heldSends := st.heldSends ++ [held] }, actions)
            else
              match State.assembleDatagramBlocked prim
                  { st with currentTime := now } space frames with
              | .error e => .error e
              | .ok (.error .congestion) => .ok (st, actions)
              | .ok (.error .antiAmplification) =>
                  let held : HeldSend := { space := space, frames := frames }
                  .ok ({ st with heldSends := st.heldSends ++ [held] }, actions)
              | .ok (.ok (st', datagram)) =>
                  .ok (st', actions ++ [.sendDatagram datagram])

/-- Emit an ACK datagram in `space` when a frame can be built from the space's received-packet
ranges at explicit time `now` and a send key is available. -/
def emitAckForSpace {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (space : PacketNumberSpace) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  let sp := st.packetSpace space
  match AckRanges.frameFields sp.ack now with
  | none => .ok (st, actions)
  | some fields =>
      match ackFrameOfFields fields with
      | none => .ok (st, actions)
      | some frame => sendFramesInSpace prim now st space [frame] actions

/-- Emit ACK datagrams for an ordered list of spaces. -/
def emitAcksOrdered {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) :
    List PacketNumberSpace → Except ConnectionError (State S × List Action)
  | [] => .ok (st, actions)
  | space :: rest =>
      match emitAckForSpace prim now st space actions with
      | .error e => .error e
      | .ok (st', acts') => emitAcksOrdered prim now st' acts' rest

/-- Emit one ACK datagram per requested space in Initial, Handshake, Application order. -/
def emitAcks {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) (spaces : List PacketNumberSpace) :
    Except ConnectionError (State S × List Action) :=
  if spaces.isEmpty then
    .ok (st, actions)
  else
    let ordered :=
      [PacketNumberSpace.initial, .handshake, .application].filter
        (fun space => spaces.any (fun seen => seen == space))
    emitAcksOrdered prim now st actions ordered

/-- Send a PING probe datagram in each listed space. -/
def emitProbes {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (actions : List Action) (spaces : List PacketNumberSpace) :
    Except ConnectionError (State S × List Action) :=
  match spaces with
  | [] => .ok (st, actions)
  | space :: rest =>
      match sendFramesInSpace prim now st space [.ping] actions with
      | .error e => .error e
      | .ok (st', acts') => emitProbes prim now st' acts' rest


/-- Apply one decoded packet, drive the handshake session over newly available CRYPTO bytes,
flush queued CRYPTO output, refresh peer recovery parameters, and send any lost-frame
retransmissions. A handshake-processing refusal closes the connection with its mapped close code
and emits no datagram. -/
def applyOnePacket {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (now : Time) (state : State S) (pkt : DecodedPacket) :
    Except ConnectionError (State S × List Action) :=
  match applyDecodedPacket state now pkt with
  | .error e => .error e
  | .ok stApplied =>
      let pending := stApplied.pendingStreamActions
      let stApplied0 := { stApplied with pendingStreamActions := [] }
      if stApplied0.status = .closed then
        match abortHandshakeSession handshake stApplied0 with
        | .error e => .error e
        | .ok stAborted => .ok (stAborted, pending)
      else
        match driveHandshakeLevels prim handshake tlsConfig stApplied0 with
        | .error failure =>
            .ok (closeOnHandshakeFailure handshake stApplied0 failure, [])
        | .ok stFed =>
            let stFedR := refreshRecoveryForPeerParams stFed
            match flushPendingCrypto prim stFedR with
            | .error e => .error e
            | .ok (stFlushed, acts) =>
                match flushAllRetransmits prim now stFlushed acts with
                | .error e => .error e
                | .ok (stEnd, datagramActs) => .ok (stEnd, pending ++ datagramActs)

/-- Record that a received packet with ack-eliciting frames requires an ACK in its space. -/
def noteAckSpace (spaces : List PacketNumberSpace) (pkt : DecodedPacket) :
    List PacketNumberSpace :=
  if pkt.frames.any frameIsAckEliciting then
    if spaces.any (fun seen => seen == pkt.space) then spaces
    else pkt.space :: spaces
  else spaces

/-- Apply a decoded packet list in order, driving the handshake after each packet, then emit
ACK datagrams for the spaces that received ack-eliciting packets. Stops when the connection
closes. -/
def processDecodedPacketList {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (now : Time) (state : State S) (actions : List Action)
    (ackSpaces : List PacketNumberSpace) :
    List DecodedPacket → Except ConnectionError (State S × List Action)
  | [] => emitAcks prim now state actions ackSpaces
  | pkt :: rest =>
      if state.status == .closed then
        .ok (state, actions)
      else
        match applyOnePacket prim handshake tlsConfig now state pkt with
        | .error e => .error e
        | .ok (st1, acts1) =>
            processDecodedPacketList prim handshake tlsConfig now st1 (actions ++ acts1)
              (noteAckSpace ackSpaces pkt) rest

/-- Decode and process a coalesced datagram one packet at a time with fuel on the remaining byte
length, so keys installed by an earlier packet are available to later packets, then emit ACK
datagrams for the spaces that received ack-eliciting packets. -/
def processIncrementalPackets {S : Type} (fuel : Nat) (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (now : Time) (remaining : Bytes)
    (state : State S) (actions : List Action) (ackSpaces : List PacketNumberSpace) :
    Except ConnectionError (State S × List Action) :=
  if state.status == .closed then
    .ok (state, actions)
  else
    match remaining with
    | [] => emitAcks prim now state actions ackSpaces
    | _ :: _ =>
        match fuel with
        | 0 => .error (.codec .truncated)
        | fuel + 1 =>
            match decodeFirstPacket prim state remaining with
            | .error e => .error e
            | .ok (pkt, rest) =>
                match applyOnePacket prim handshake tlsConfig now state pkt with
                | .error e => .error e
                | .ok (st1, acts1) =>
                    processIncrementalPackets fuel prim handshake tlsConfig now rest st1
                      (actions ++ acts1) (noteAckSpace ackSpaces pkt)

/-- Whether a space's recovery deadline is at or before `now`. -/
def spaceDue (sp : PacketSpace) (now : Time) : Bool :=
  match sp.nextDeadline with
  | some deadline => decide (deadline ≤ now)
  | none => false

/-- Apply a space's recovery timer expiry when its deadline has elapsed, returning the updated
state and whether a probe must be sent. -/
def applySpaceTimeout {S : Type} (st : State S) (space : PacketNumberSpace) (now : Time) :
    State S × Bool :=
  let sp := st.packetSpace space
  if sp.discarded || !spaceDue sp now then
    (st, false)
  else
    let (sp', outcome) := PacketSpace.onTimeout sp now
    (st.withPacketSpace space sp', outcome.probe)

/-- Send `frames` in the application packet-number space at explicit time `now`, using the
existing 1-RTT packet assembly, congestion admission, and retransmission bookkeeping. A
connection without usable 1-RTT send keys refuses with `keysUnavailable`; a congestion-blocked
in-flight send refuses with `invalidState`; both leave the state unchanged. A send refused by
the anti-amplification limit is withheld in order without consuming state. -/
def sendApplicationFrames {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S)
    (frames : List Frame) : Except ConnectionError (State S × List Action) :=
  if !st.heldSends.isEmpty then
    match State.assembleDatagramBlocked prim
        { st with currentTime := now } .application frames with
    | .error e => .error e
    | .ok (.error .congestion) => .error .invalidState
    | .ok (.ok _) =>
        let held : HeldSend := { space := .application, frames := frames }
        .ok ({ st with heldSends := st.heldSends ++ [held] }, [])
    | .ok (.error .antiAmplification) =>
        let held : HeldSend := { space := .application, frames := frames }
        .ok ({ st with heldSends := st.heldSends ++ [held] }, [])
  else
    match State.assembleDatagramBlocked prim
        { st with currentTime := now } .application frames with
    | .error e => .error e
    | .ok (.error .congestion) => .error .invalidState
    | .ok (.error .antiAmplification) =>
        let held : HeldSend := { space := .application, frames := frames }
        .ok ({ st with heldSends := st.heldSends ++ [held] }, [])
    | .ok (.ok (st', datagram)) => .ok (st', [.sendDatagram datagram])

/-- First peer close frame in a packet's frame list, respecting packet-number space legality. -/
def firstPeerCloseFrame (space : PacketNumberSpace) : List Frame → Option CloseInfo
  | [] => none
  | frame :: rest =>
      match frameSpaceRefusal space frame with
      | some _ => firstPeerCloseFrame space rest
      | none =>
          match peerCloseInfoFromFrame frame with
          | some info => some info
          | none => firstPeerCloseFrame space rest

/-- Scan a datagram's packets in closing state for a peer close frame without applying other
frames or transmitting acknowledgements. -/
def scanClosingPackets (fuel : Nat) (prim : CryptoPrimitives) (state : State S)
    (remaining : Bytes) : Except ConnectionError (Option CloseInfo) :=
  match remaining with
  | [] => .ok none
  | _ :: _ =>
      match fuel with
      | 0 => .error (.codec .truncated)
      | fuel + 1 =>
          match decodeFirstPacket prim state remaining with
          | .error e => .error e
          | .ok (pkt, rest) =>
              match firstPeerCloseFrame pkt.space pkt.frames with
              | some info => .ok (some info)
              | none => scanClosingPackets fuel prim state rest

/-- Handle a datagram while closing: a peer close frame transitions to closed with the peer's
close information and a `connectionClosed` action; otherwise the received bytes are recorded
and any withheld close datagram admitted by the larger budget is released. -/
def processClosingDatagram {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (now : Time) (state : State S) (bytes : Bytes) :
    Except ConnectionError (State S × List Action) :=
  if bytes = [] then
    .error (.codec .truncated)
  else
    let accepted : State S :=
      { state with
          bytesReceived := state.bytesReceived + bytes.length
          lastActivity := now
          currentTime := now }
    match scanClosingPackets (bytes.length + 1) prim accepted bytes with
    | .error e => .error e
    | .ok (some info) =>
        match abortHandshakeSession handshake accepted with
        | .error e => .error e
        | .ok stAborted =>
            let closed := State.enterClosed stAborted info
            .ok (closed, [.connectionClosed info])
    | .ok none => releaseHeldSends prim now accepted []

/-- Retransmit the recorded local close frame during closing when no withheld datagram is
already queued. -/
def retransmitCloseFrame {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S) :
    Except ConnectionError (State S × List Action) :=
  if st.heldSends.isEmpty then
    match st.closeFrame, st.closePacketSpace with
    | some frame, some space =>
        sendFramesInSpace prim now st space [frame] []
    | _, _ => .ok (st, [])
  else
    .ok (st, [])

/-- Handle a local transport or application close request at explicit time `now`: record the
close information, clear pending work, enter closing, send or withhold the close frame, and
emit the `connectionClosed` action. -/
def handleLocalClose {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (now : Time) (state : State S) (application : Bool) (code : Nat) (reason : Bytes) :
    Except ConnectionError (State S × List Action) :=
  let info := localCloseInfo code reason
  let frame? :=
    if application then applicationCloseFrame code reason
    else transportCloseFrame code reason
  let space? :=
    if application then State.applicationCloseSpace state
    else State.transportCloseSpace state
  match frame? with
  | none => .error (.codec .overflow)
  | some frame =>
      let base := State.clearTransient state
      let stOpening : State S :=
        { base with
            status := .closing
            closeInfo := some info
            idleDeadline := none
            closingDeadline := some (now + closingDrainTimeoutNs)
            closeFrame := some frame
            closePacketSpace := space? }
      match abortHandshakeSession handshake stOpening with
      | .error e => .error e
      | .ok stOpeningAborted =>
          match space? with
          | none => .ok (stOpeningAborted, [.connectionClosed info])
          | some space =>
              match sendFramesInSpace prim now stOpeningAborted space [frame] [] with
              | .error e => .error e
              | .ok (stSent, acts) =>
                  .ok (stSent, acts ++ [.connectionClosed info])

/-- Flush queued read-credit frames (`MAX_STREAM_DATA`/`MAX_DATA`) into an application-space
datagram when 1-RTT send keys are usable. An empty queue yields no actions; discarded or missing
1-RTT send state retains the queue; a congestion refusal keeps the queue and yields no actions;
an anti-amplification withholding send moves the frames into the withheld-send queue and clears
the pending queue; any other error propagates. -/
def flushPendingCreditFrames {S : Type} (prim : CryptoPrimitives) (now : Time) (st : State S) :
    Except ConnectionError (State S × List Action) :=
  match st.pendingCreditFrames with
  | [] => .ok (st, [])
  | frames =>
      if st.applicationSpace.discarded || st.keys.oneRtt.discarded ||
          st.keys.oneRtt.send.isNone then
        .ok (st, [])
      else
        match sendApplicationFrames prim now st frames with
        | .error .invalidState => .ok (st, [])
        | .error e => .error e
        | .ok (stSent, acts) =>
            .ok ({ stSent with pendingCreditFrames := [] }, acts)

/-- Run an open-state event handler and then flush queued read-credit frames when the resulting
connection is still open, appending any credit datagram action after the handler's actions.
Closing and closed results do not flush. -/
def flushAfterOpenHandler {S : Type} (prim : CryptoPrimitives) (now : Time)
    (result : Except ConnectionError (State S × List Action)) :
    Except ConnectionError (State S × List Action) :=
  match result with
  | .error e => .error e
  | .ok (st', acts) =>
      if st'.status = .handshaking || st'.status = .established then
        match flushPendingCreditFrames prim now st' with
        | .error e => .error e
        | .ok (stF, creditActs) => .ok (stF, acts ++ creditActs)
      else
        .ok (st', acts)

/-- Handle one event on an open (handshaking or established) connection. -/
def stepOpen {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S) (now : Time)
    (state : State S) (event : Event) : Except ConnectionError (State S × List Action) :=
  match event with
      | .receiveDatagram bytes =>
          if bytes = [] then
            .error (.codec .truncated)
          else
            let tlsConfig := tlsConfigOf state.config
            if bytes.length < 1200 then
              match decodeDatagram prim state bytes with
              | .error e => .error e
              | .ok packets =>
                  if packets.any (fun pkt => pkt.space == .initial) then
                    .ok (state, [])
                  else
                    let accepted0 : State S :=
                      { state with
                          bytesReceived := state.bytesReceived + bytes.length
                          currentTime := now }
                    let accepted := State.touchActivity accepted0 now
                    match releaseHeldSends prim now accepted [] with
                    | .error e => .error e
                    | .ok (stRel, relActs) =>
                        match processDecodedPacketList prim handshake tlsConfig now stRel
                            relActs [] packets with
                        | .error e => .error e
                        | .ok (stP, actsP) => drainAfterReceive prim now stP actsP
            else
              let accepted0 : State S :=
                { state with
                    bytesReceived := state.bytesReceived + bytes.length
                    currentTime := now }
              let accepted := State.touchActivity accepted0 now
              match releaseHeldSends prim now accepted [] with
              | .error e => .error e
              | .ok (stRel, relActs) =>
                  match processIncrementalPackets (bytes.length + 1) prim handshake tlsConfig
                      now bytes stRel relActs [] with
                  | .error e => .error e
                  | .ok (stP, actsP) => drainAfterReceive prim now stP actsP
      | .timerExpired =>
          if State.idleExpired state now then
            let info := idleCloseInfo
            match abortHandshakeSession handshake state with
            | .error e => .error e
            | .ok stAborted =>
                let closed := State.enterClosed stAborted info
                .ok (closed, [.connectionClosed info])
          else
            let spaces : List PacketNumberSpace := [.initial, .handshake, .application]
            let due :=
              spaces.filter (fun space =>
                let sp := state.packetSpace space
                !sp.discarded && spaceDue sp now)
            match due with
            | [] =>
                match state.nextDeadline with
                | some deadline => .ok (state, [.armTimer deadline])
                | none => .ok (state, [])
            | _ :: _ =>
                let stTime := { state with currentTime := now }
                let collectProbe (acc : State S × List PacketNumberSpace)
                    (space : PacketNumberSpace) : State S × List PacketNumberSpace :=
                  let (st, probes) := acc
                  let result := applySpaceTimeout st space now
                  (result.1, if result.2 then probes ++ [space] else probes)
                let folded := spaces.foldl collectProbe (stTime, [])
                let st1 := folded.1
                let probes := folded.2
                match flushAllRetransmits prim now st1 [] with
                | .error e => .error e
                | .ok (st2, acts2) =>
                    let pingSpaces :=
                      probes.filter (fun space =>
                        (st1.packetSpace space).retransmitFrames.isEmpty)
                    match emitProbes prim now st2 acts2 pingSpaces with
                    | .error e => .error e
                    | .ok (st3, acts3) =>
                        let acts :=
                          match st3.nextDeadline with
                          | some deadline => acts3 ++ [.armTimer deadline]
                          | none => acts3
                        .ok (st3, acts)
      | .issueConnectionId cid token =>
          match applyIssueConnectionId state cid token with
          | .error e => .error e
          | .ok st' => .ok (st', [])
      | .retireConnectionId sequence =>
          match applyRetireConnectionId state sequence with
          | .error e => .error e
          | .ok st' => .ok (st', [])
      | .openStream kind =>
          match StreamTable.openStream state.streams kind with
          | .error e => .error (.stream e)
          | .ok (sid, streams') =>
              .ok ({ state with streams := streams' }, [.streamAccepted sid])
      | .acceptStream =>
          match state.streams.acceptQueue with
          | [] => .ok (state, [])
          | _ :: _ =>
              match StreamTable.acceptStream state.streams with
              | .error e => .error (.stream e)
              | .ok (sid, streams') =>
                  .ok ({ state with streams := streams' }, [.streamAccepted sid])
      | .writeStream sid data fin =>
          if !state.streams.hasStream sid then
            .error .streamNotFound
          else
            match StreamTable.write state.streams sid data fin with
            | .error e => .error (.stream e)
            | .ok (streams', frames) =>
                sendApplicationFrames prim now { state with streams := streams' } frames
      | .finishStream sid =>
          if !state.streams.hasStream sid then
            .error .streamNotFound
          else
            match StreamTable.finish state.streams sid with
            | .error e => .error (.stream e)
            | .ok (streams', frames) =>
                sendApplicationFrames prim now { state with streams := streams' } frames
      | .resetStream sid code =>
          if !state.streams.hasStream sid then
            .error .streamNotFound
          else
            match StreamTable.reset state.streams sid code with
            | .error e => .error (.stream e)
            | .ok (streams', frames) =>
                sendApplicationFrames prim now { state with streams := streams' } frames
      | .stopSending sid code =>
          if !state.streams.hasStream sid then
            .error .streamNotFound
          else
            match StreamTable.stopSending state.streams sid code with
            | .error e => .error (.stream e)
            | .ok (streams', frames) =>
                sendApplicationFrames prim now { state with streams := streams' } frames
      | .readStream sid maxBytes =>
          if !state.streams.hasStream sid then
            .error .streamNotFound
          else
            match StreamTable.read state.streams sid maxBytes with
            | .error e => .error (.stream e)
            | .ok (data, fin, streams') =>
                let base := { state with streams := streams' }
                if data.length > 0 then
                  match StreamTable.replenishReadCredit streams' sid data.length with
                  | .error e => .error (.stream e)
                  | .ok (streams'', frames) =>
                      .ok ({ base with
                              streams := streams''
                              pendingCreditFrames :=
                                base.pendingCreditFrames ++ frames },
                        [.streamData sid data fin])
                else
                  .ok (base, [.streamData sid data fin])
      | .close code reason =>
          handleLocalClose prim handshake now state false code reason
      | .closeApplication code reason =>
          handleLocalClose prim handshake now state true code reason

/-- Advance the connection state by one event at explicit time `now`. A closed connection
absorbs datagrams and timer expiries without actions and refuses other events with
`connectionClosed`. A closing connection handles peer close frames and its drain timer, and
refuses other events with `connectionClosed`. An open connection that successfully decodes a
datagram shorter than 1200 bytes containing any Initial packet discards it, returning the
unchanged state and no actions; others are processed packet by packet with handshake feeding,
key installation, CRYPTO output, loss retransmission, and ACK emission. An explicit timer
expiry checks the idle deadline first and then runs recovery loss or PTO handling for elapsed
space deadlines, sends retransmissions or PING probes, and arms the next deadline. Local
connection-ID issue and retirement events update the local manager with typed refusals; local
transport and application close requests record close information, enter closing, and send or
withhold the close frame. Read requests with consumed bytes regularly replenish receive flow
credit and queue the `MAX_STREAM_DATA`/`MAX_DATA` frames, flushed into an application-space
datagram after the handler when the connection remains open and the 1-RTT congestion and key
state admit it. A handshake abort failure on close returns `ConnectionError.handshake` with no
returned state or actions. -/
def step {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S) (now : Time)
    (state : State S) (event : Event) : Except ConnectionError (State S × List Action) :=
  match state.status with
  | .closed =>
      match event with
      | .receiveDatagram _ => .ok (state, [])
      | .timerExpired => .ok (state, [])
      | _ => .error .connectionClosed
  | .closing =>
      match event with
      | .receiveDatagram bytes => processClosingDatagram prim handshake now state bytes
      | .timerExpired =>
          let closingInfo :=
            match state.closeInfo with
            | some info => info
            | none => { errorCode := 0, frameType := none, reason := [], source := .local }
          match state.closingDeadline with
          | none =>
              let closedState := State.enterClosed state closingInfo
              .ok (closedState, [])
          | some deadline =>
              if now < deadline then
                match retransmitCloseFrame prim now state with
                | .error e => .error e
                | .ok (st1, acts1) => .ok (st1, acts1 ++ [.armTimer deadline])
              else
                let closedState := State.enterClosed state closingInfo
                .ok (closedState, [])
      | _ => .error .connectionClosed
  | _ => flushAfterOpenHandler prim now (stepOpen prim handshake now state event)

end Engine
end Connection
end Quic
