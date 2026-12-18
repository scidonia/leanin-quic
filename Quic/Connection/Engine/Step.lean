import Quic.Connection.Engine.Packet

/-!
# Connection-engine construction and step dispatch

`create` validates the configuration, derives the Initial packet-protection keys, installs the
local Initial connection ID, and constructs the three packet-number spaces, key table, and
stream table with no handshake session yet. `step` absorbs datagrams and timer expiries: it
parses protected datagrams, records received packet numbers and CRYPTO stream data, and refuses
event kinds without an implemented handler with `ConnectionError.unsupportedFeature`. A datagram
shorter than 1200 bytes that carries an Initial packet is discarded once it decodes
successfully, for both client and server roles, per RFC 9000 §14.1; decode refusals take
precedence over the discard. A closed connection absorbs datagrams and timer expiries silently
and refuses application requests with `connectionClosed`.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Validate configuration connection-ID lengths and structural transport parameters, then build
the initial connection state. -/
def create {S : Type} (config : Config) (prim : CryptoPrimitives)
    (handshake : Handshake S) : Except ConnectionError (State S × List Action) :=
  let _ := handshake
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
                let state : State S :=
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
                .ok (state, [])

/-- Apply one received frame. PADDING and PING are accepted, CRYPTO data is reassembled into the
space's receive buffer, and frames without an implemented handler are refused with
`unsupportedFeature`. -/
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

/-- Apply every decoded packet of a datagram and account the received datagram bytes. -/
def applyDecodedPackets {S : Type} (state : State S) (now : Time) (receivedBytes : Nat) :
    List DecodedPacket → Except ConnectionError (State S)
  | [] =>
      .ok { state with
            bytesReceived := state.bytesReceived + receivedBytes
            lastActivity := now }
  | pkt :: rest =>
      match applyDecodedPacket state now pkt with
      | .error e => .error e
      | .ok next => applyDecodedPackets next now receivedBytes rest

/-- Advance the connection state by one event at explicit time `now`. A closed connection
absorbs datagrams and timer expiries without actions and refuses other events with
`connectionClosed`. An open connection that successfully decodes a datagram shorter than 1200
bytes containing any Initial packet discards it, returning the unchanged state and no actions;
datagrams without an Initial packet and Initial-carrying datagrams at least 1200 bytes long
are processed normally. -/
def step {S : Type} (prim : CryptoPrimitives) (handshake : Handshake S) (now : Time)
    (state : State S) (event : Event) : Except ConnectionError (State S × List Action) :=
  let _ := handshake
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
            match decodeDatagram prim state bytes with
            | .error e => .error e
            | .ok packets =>
                if bytes.length < 1200 && packets.any (fun pkt => pkt.space == .initial) then
                  .ok (state, [])
                else
                  match applyDecodedPackets state now bytes.length packets with
                  | .error e => .error e
                  | .ok st' => .ok (st', [])
      | .timerExpired => .ok (state, [])
      | _ => .error .unsupportedFeature

end Engine
end Connection
end Quic
