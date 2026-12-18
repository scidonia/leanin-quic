import QuicCheck.Contracts.ConnectionEngine.Packet

/-!
# Connection-engine behavior contract groups

`ConnectionEngine.groups` collects the behavior contract groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine

def groups : List CheckGroup := Packet.groups

end ConnectionEngine
end Contracts
end QuicCheck
