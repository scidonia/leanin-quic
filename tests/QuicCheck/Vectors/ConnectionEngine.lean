import QuicCheck.Vectors.ConnectionEngine.Packet
import QuicCheck.Vectors.ConnectionEngine.Handshake

/-!
# Connection-engine helper check groups

`ConnectionEngine.groups` collects the helper check groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine

def groups : List CheckGroup := Packet.groups ++ Handshake.groups

end ConnectionEngine
end Vectors
end QuicCheck
