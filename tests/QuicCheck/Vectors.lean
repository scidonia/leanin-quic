import QuicCheck.Vectors.Varint
import QuicCheck.Vectors.PacketNumber
import QuicCheck.Vectors.StreamId
import QuicCheck.Vectors.Packet
import QuicCheck.Vectors.Frame
import QuicCheck.Vectors.TransportParams
import QuicCheck.Vectors.StreamSend
import QuicCheck.Vectors.StreamReceive
import QuicCheck.Vectors.StreamFlow
import QuicCheck.Vectors.Crypto
import QuicCheck.Vectors.Keys
import QuicCheck.Vectors.Protection
import QuicCheck.Vectors.StreamData
import QuicCheck.Vectors.Handshake
import QuicCheck.Vectors.Tls
import QuicCheck.Vectors.ConnectionIds
import QuicCheck.Vectors.ConnectionParams
import QuicCheck.Vectors.Ack
import QuicCheck.Vectors.Recovery
import QuicCheck.Vectors.ConnectionEngine

/-!
# Registered vector check groups

`Vectors.groups` collects the check groups under `tests/QuicCheck/Vectors/`. A contract registry
can be appended to the list in `QuicCheck.main`, or exposed here for the same purpose.
-/

namespace QuicCheck
namespace Vectors

def groups : List CheckGroup :=
  Varint.groups ++ PacketNumber.groups ++ StreamId.groups ++ Packet.groups ++ Frame.groups
    ++ TransportParams.groups ++ StreamSend.groups ++ StreamReceive.groups
    ++ StreamFlow.groups ++ Crypto.groups ++ Keys.groups ++ Protection.groups
    ++ StreamData.groups ++ Handshake.groups ++ Tls.groups
    ++ ConnectionIds.groups ++ ConnectionParams.groups
    ++ Ack.groups ++ Recovery.groups ++ ConnectionEngine.groups

end Vectors
end QuicCheck
