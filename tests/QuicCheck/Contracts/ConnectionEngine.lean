import QuicCheck.Contracts.ConnectionEngine.Packet
import QuicCheck.Contracts.ConnectionEngine.Handshake

/-!
# Connection-engine behavior contract groups

`ConnectionEngine.groups` collects the behavior contract groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine

def groups : List CheckGroup := Packet.groups ++ Handshake.groups

end ConnectionEngine
end Contracts
end QuicCheck
