import QuicCheck.Contracts.ConnectionEngine.Packet
import QuicCheck.Contracts.ConnectionEngine.Handshake
import QuicCheck.Contracts.ConnectionEngine.Recovery

/-!
# Connection-engine behavior contract groups

`ConnectionEngine.groups` collects the behavior contract groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine

def groups : List CheckGroup := Packet.groups ++ Handshake.groups ++ Recovery.groups

end ConnectionEngine
end Contracts
end QuicCheck
