import QuicDriverCheck
import QuicDriverCheck.Contracts.Handshake
import QuicDriverCheck.Contracts.IdleTimeout
import QuicDriverCheck.Contracts.Close

/-!
# Public-API behavior groups

`Contracts.groups` collects the loopback connection-driver behavior groups in order.
-/

namespace QuicDriverCheck
namespace Contracts

open QuicDriverCheck

def groups : List CheckGroup :=
  [ Handshake.group, IdleTimeout.group, Close.group ]

end Contracts
end QuicDriverCheck
