import Quic.Connection.Engine.Types

/-!
# Packet-number spaces and per-level keys

This module constructs empty Initial, Handshake, and Application packet-number spaces and
installs Initial packet-protection keys derived from the client's first Destination Connection
ID. Each space has independent packet numbering, ACK state, recovery state, and CRYPTO streams.
0-RTT keys are never installed; Handshake and 1-RTT entries remain absent until TLS traffic
secrets arrive.
-/

namespace Quic
namespace Connection
namespace Engine

namespace PacketSpace

/-- Empty packet-number space with the supplied maximum datagram size, maximum ACK delay
(nanoseconds), and ACK delay exponent. Packet numbering starts at zero and the CRYPTO receive
buffer starts empty. -/
def empty (space : PacketNumberSpace) (maxDatagramSize maxAckDelay ackDelayExponent : Nat) :
    PacketSpace :=
  { space := space
    nextPacketNumber := 0
    ack := AckRanges.empty ackDelayExponent
    recovery := RecoveryState.initial maxDatagramSize maxAckDelay ackDelayExponent
    cryptoRecv := RecvData.initial cryptoStreamReceiveLimit
    cryptoSendOffset := 0
    sentFrames := []
    discarded := false }

end PacketSpace

namespace KeyTable

/-- Key table with no entries installed. -/
def empty : KeyTable := {}

/-- Key table with the Initial send and receive keys derived from `dcid` for the local
endpoint's role (the role supplies the send key direction; the opposite direction is the receive
key). Refusals from the key schedule map to `ConnectionError.protection`. -/
def withInitialKeys (prim : CryptoPrimitives) (dcid : Bytes) (role : Endpoint) :
    Except ConnectionError KeyTable :=
  let sendDir : Direction :=
    match role with
    | .client => .client
    | .server => .server
  let recvDir : Direction :=
    match role with
    | .client => .server
    | .server => .client
  match deriveInitialKeys prim dcid sendDir with
  | .error e => .error (.protection (.crypto e))
  | .ok sendKeys =>
      match deriveInitialKeys prim dcid recvDir with
      | .error e => .error (.protection (.crypto e))
      | .ok recvKeys =>
          .ok
            { initial :=
                { send := some (PacketSendState.init sendKeys)
                  receive := some recvKeys
                  receiveKeyPhase := false
                  discarded := false }
              zeroRtt := LevelKeys.empty
              handshake := LevelKeys.empty
              oneRtt := LevelKeys.empty }

end KeyTable

end Engine
end Connection
end Quic
