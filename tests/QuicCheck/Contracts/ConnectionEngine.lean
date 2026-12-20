import QuicCheck.Contracts.ConnectionEngine.Packet
import QuicCheck.Contracts.ConnectionEngine.Handshake
import QuicCheck.Contracts.ConnectionEngine.Recovery
import QuicCheck.Contracts.ConnectionEngine.Streams
import QuicCheck.Contracts.ConnectionEngine.Close
import QuicCheck.Contracts.ConnectionEngine.Exchange
import QuicCheck.Contracts.ConnectionEngine.Retry

/-!
# Connection-engine behavior contract groups

`ConnectionEngine.groups` collects the behavior contract groups for `Quic.Connection.Engine`.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionEngine

def groups : List CheckGroup :=
  Packet.groups ++ Handshake.groups ++ Recovery.groups ++ Streams.groups ++ Close.groups
    ++ Exchange.groups ++ Retry.groups


end ConnectionEngine
end Contracts
end QuicCheck
