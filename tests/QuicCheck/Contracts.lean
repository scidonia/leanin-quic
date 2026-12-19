import QuicCheck.Contracts.Varint
import QuicCheck.Contracts.PacketNumber
import QuicCheck.Contracts.StreamId
import QuicCheck.Contracts.ConnectionIds
import QuicCheck.Contracts.Packet
import QuicCheck.Contracts.Frame
import QuicCheck.Contracts.TransportParams
import QuicCheck.Contracts.StreamSend
import QuicCheck.Contracts.StreamReceive
import QuicCheck.Contracts.StreamFlow
import QuicCheck.Contracts.Crypto
import QuicCheck.Contracts.Keys
import QuicCheck.Contracts.Protection
import QuicCheck.Contracts.StreamData
import QuicCheck.Contracts.Handshake
import QuicCheck.Contracts.Tls
import QuicCheck.Contracts.ConnectionParams
import QuicCheck.Contracts.Ack
import QuicCheck.Contracts.Recovery
import QuicCheck.Contracts.ConnectionEngine

/-!
# Registered behavior contract groups

`Contracts.groups` collects the public-API behavior contract groups under
`tests/QuicCheck/Contracts/`.
-/

namespace QuicCheck
namespace Contracts

def groups : List CheckGroup :=
  Varint.groups ++ PacketNumber.groups ++ StreamId.groups ++ Packet.groups
    ++ Frame.groups ++ TransportParams.groups ++ StreamSend.groups ++ StreamReceive.groups
    ++ StreamFlow.groups ++ Crypto.groups ++ Keys.groups ++ Protection.groups
    ++ StreamData.groups ++ Handshake.groups ++ Tls.groups
    ++ ConnectionIds.groups ++ ConnectionParams.groups
    ++ Ack.groups ++ Recovery.groups ++ ConnectionEngine.groups

end Contracts
end QuicCheck
