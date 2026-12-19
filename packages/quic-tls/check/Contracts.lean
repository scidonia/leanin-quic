import Check
import Contracts.Config

/-!
# Public-API behavior groups

`Contracts.groups` collects the public behavior groups under `check/Contracts/`, and
`Contracts.peerGroups` collects the independent-peer groups.
-/

namespace QuicTlsCheck
namespace Contracts

def groups : List CheckGroup := Config.groups

def peerGroups : List CheckGroup := []

end Contracts
end QuicTlsCheck
