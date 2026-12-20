import QuicCheck.Vectors.ConnectionEngine.Packet
import QuicCheck.Vectors.ConnectionEngine.Handshake
import QuicCheck.Vectors.ConnectionEngine.Recovery
import QuicCheck.Vectors.ConnectionEngine.Streams
import QuicCheck.Vectors.ConnectionEngine.Close
import QuicCheck.Vectors.ConnectionEngine.Exchange
import QuicCheck.Vectors.ConnectionEngine.Retry

/-!
# Connection-engine helper check groups

`ConnectionEngine.groups` collects the helper check groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine

def groups : List CheckGroup :=
  Packet.groups ++ Handshake.groups ++ Recovery.groups ++ Streams.groups ++ Close.groups
    ++ Exchange.groups ++ Retry.groups


end ConnectionEngine
end Vectors
end QuicCheck
