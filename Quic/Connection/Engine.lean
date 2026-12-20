import Quic.Connection.Engine.Types
import Quic.Connection.Engine.Close
import Quic.Connection.Engine.Level
import Quic.Connection.Engine.Recovery
import Quic.Connection.Engine.Packet
import Quic.Connection.Engine.Streams
import Quic.Connection.Engine.Handshake
import Quic.Connection.Engine.Ids
import Quic.Connection.Engine.Retry
import Quic.Connection.Engine.Step

/-!
# Pure QUIC connection engine

The connection-engine root module exposes the immutable connection state, configuration,
events, actions, packet-number spaces, per-level key table, stream table, and observations over
explicit `Quic.Time`. Construction and stepping are pure functions; a driver supplies datagrams
and timer expiries and executes the returned datagram, timer, stream, and close actions. Client
Retry handling verifies the Retry Integrity Tag against the original destination connection ID
and adopts the Retry connection ID, token, and re-derived Initial keys.
-/

namespace Quic
namespace Connection
namespace Engine

end Engine
end Connection
end Quic
