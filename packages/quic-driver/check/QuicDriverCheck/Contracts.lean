import QuicDriverCheck
import QuicDriverCheck.Contracts.Handshake
import QuicDriverCheck.Contracts.IdleTimeout
import QuicDriverCheck.Contracts.Close
import QuicDriverCheck.Contracts.Streams
import QuicDriverCheck.Contracts.FlowControl
import QuicDriverCheck.Contracts.ResetStop
import QuicDriverCheck.Contracts.ServerIsolation
import QuicDriverCheck.Contracts.Refusals
import QuicDriverCheck.Contracts.ServerClose
import QuicDriverCheck.Contracts.Retry

/-!
# Public-API behavior groups

`Contracts.groups` collects the loopback connection-driver behavior groups in order.
-/

namespace QuicDriverCheck
namespace Contracts

open QuicDriverCheck

def groups : List CheckGroup :=
  [ Handshake.group, IdleTimeout.group, Close.group, Streams.group, FlowControl.group,
    ResetStop.group, ServerIsolation.group, Refusals.group, ServerClose.group, Retry.group ]

end Contracts
end QuicDriverCheck
