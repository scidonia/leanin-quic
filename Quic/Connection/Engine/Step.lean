import Quic.Connection.Engine.Packet
import Quic.Connection.Engine.Handshake
import Quic.Connection.Engine.Ids

/-!
# Connection-engine construction and step dispatch

`create` validates the configuration, derives the Initial packet-protection keys, installs the
local Initial connection ID, constructs the three packet-number spaces, key table, and stream
table, starts the pure `Quic.Handshake` session with the local transport parameters, cipher
suites, and ALPN offers encoded through `Quic.Tls.makeHandshakeConfig`, folds start and drain
events through `Tls.processEvents`, and flushes queued CRYPTO output into protected datagrams
(a client's Initial flight is emitted as datagram actions).

`step` absorbs datagrams and timer expiries. Received datagrams are parsed packet by packet so a
packet that installs new traffic keys makes the following coalesced packet decryptable; each
packet updates ACK ranges, reassembles CRYPTO and applies CRYPTO, HANDSHAKE_DONE,
NEW_CONNECTION_ID, and RETIRE_CONNECTION_ID frames, then newly contiguous CRYPTO bytes are fed
once per level to the handshake session with the matching TLS phase, keys are installed,
transport parameters and ALPN are validated on completion, and CRYPTO responses are assembled
into datagram actions. A datagram shorter than 1200 bytes that carries an Initial packet is
discarded once it decodes successfully, for both client and server roles, per RFC 9000 §14.1;
decode refusals take precedence over the discard. TLS, ALPN, and transport-parameter failures
close the connection with their mapped QUIC close codes. A closed connection absorbs datagrams
and timer expiries silently and refuses application requests with `connectionClosed`.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Map a TLS configuration refusal at construction time to a connection-engine error. -/
def createTlsConfigError : TlsError → ConnectionError
  | .localTransportParametersInvalid e => .transportParameter (.structurallyInvalid e)
  | e => .tls e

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
        let activeLimit :=
          match config.localTransportParameters.activeConnectionIdLimit with
          | some v => v.value
          | none => 2
        match ConnectionIds.issue (ConnectionIds.empty activeLimit) config.localInitialScid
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
                let initialSpace :=
                  PacketSpace.empty .initial config.maxDatagramSize maxAckDelay ackDelayExponent
                let handshakeSpace :=
                  PacketSpace.empty .handshake config.maxDatagramSize maxAckDelay ackDelayExponent
                let applicationSpace :=
                  PacketSpace.empty .application config.maxDatagramSize maxAckDelay ackDelayExponent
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
                    idleDeadline := none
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
                                match flushPendingCrypto prim st2 with
                                | .error e => .error e
                                | .ok result => .ok result

/-- Apply one received frame. PADDING and PING are accepted, CRYPTO data is reassembled into the
space's receive buffer, HANDSHAKE_DONE updates handshake confirmation, NEW_CONNECTION_ID and
RETIRE_CONNECTION_ID update peer/local connection-ID state with typed refusals, and frames
without an implemented handler are refused with `unsupportedFeature`. -/
def applyReceivedFrame {S : Type} (state : State S) (space : PacketNumberSpace) (frame : Frame) :
    Except ConnectionError (State S) :=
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
  | _ => .error .unsupportedFeature

/-- Apply a list of received frames in order. -/
def applyReceivedFrames {S : Type} (state : State S) (space : PacketNumberSpace) :
    List Frame → Except ConnectionError (State S)
  | [] => .ok state
  | frame :: rest =>
      match applyReceivedFrame state space frame with
      | .error e => .error e
      | .ok next => applyReceivedFrames next space rest

/-- Record a decoded packet's reception: first-Initial peer connection-ID tracking, packet-number
ACK ranges, and frame processing. -/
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
  applyReceivedFrames state1 pkt.space pkt.frames

/-- Apply one decoded packet, drive the handshake session over newly available CRYPTO bytes, and
flush queued CRYPTO output. A handshake-processing refusal closes the connection with its mapped
close code and emits no CRYPTO datagram. -/
def applyOnePacket {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (now : Time) (state : State S) (pkt : DecodedPacket) :
    Except ConnectionError (State S × List Action) :=
  match applyDecodedPacket state now pkt with
  | .error e => .error e
  | .ok stApplied =>
      match driveHandshakeLevels prim handshake tlsConfig stApplied with
      | .error failure =>
          .ok (closeOnHandshakeFailure handshake stApplied failure, [])
      | .ok stFed => flushPendingCrypto prim stFed

/-- Apply a decoded packet list in order, driving the handshake after each packet. Stops when the
connection closes. -/
def processDecodedPacketList {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S)
    (tlsConfig : TlsConfig) (now : Time) (state : State S) (actions : List Action) :
    List DecodedPacket → Except ConnectionError (State S × List Action)
  | [] => .ok (state, actions)
  | pkt :: rest =>
      if state.status == .closed then
        .ok (state, actions)
      else
        match applyOnePacket prim handshake tlsConfig now state pkt with
        | .error e => .error e
        | .ok (st1, acts1) =>
            processDecodedPacketList prim handshake tlsConfig now st1 (actions ++ acts1) rest

/-- Decode and process a coalesced datagram one packet at a time with fuel on the remaining byte
length, so keys installed by an earlier packet are available to later packets. -/
def processIncrementalPackets {S : Type} (fuel : Nat) (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (now : Time) (remaining : Bytes)
    (state : State S) (actions : List Action) :
    Except ConnectionError (State S × List Action) :=
  if state.status == .closed then
    .ok (state, actions)
  else
    match remaining with
    | [] => .ok (state, actions)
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
                      (actions ++ acts1)

/-- Advance the connection state by one event at explicit time `now`. A closed connection
absorbs datagrams and timer expiries without actions and refuses other events with
`connectionClosed`. An open connection that successfully decodes a datagram shorter than 1200
bytes containing any Initial packet discards it, returning the unchanged state and no actions;
others are processed packet by packet with handshake feeding, key installation, and CRYPTO
output. Local connection-ID issue and retirement events update the local manager with typed
refusals. -/
def step {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S) (now : Time)
    (state : State S) (event : Event) : Except ConnectionError (State S × List Action) :=
  match state.status with
  | .closed =>
      match event with
      | .receiveDatagram _ => .ok (state, [])
      | .timerExpired => .ok (state, [])
      | _ => .error .connectionClosed
  | _ =>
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
                    let accepted :=
                      { state with
                          bytesReceived := state.bytesReceived + bytes.length
                          lastActivity := now }
                    processDecodedPacketList prim handshake tlsConfig now accepted [] packets
            else
              let accepted :=
                { state with
                    bytesReceived := state.bytesReceived + bytes.length
                    lastActivity := now }
              processIncrementalPackets (bytes.length + 1) prim handshake tlsConfig now bytes
                accepted []
      | .timerExpired => .ok (state, [])
      | .issueConnectionId cid token =>
          match applyIssueConnectionId state cid token with
          | .error e => .error e
          | .ok st' => .ok (st', [])
      | .retireConnectionId sequence =>
          match applyRetireConnectionId state sequence with
          | .error e => .error e
          | .ok st' => .ok (st', [])
      | _ => .error .unsupportedFeature

end Engine
end Connection
end Quic
