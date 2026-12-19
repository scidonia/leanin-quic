import Check
import Contracts.Config
import Contracts.Mapping
import Contracts.Adapter
import Contracts.Peer

/-!
# Public-API behavior groups

`Contracts.groups` collects the public behavior groups under `check/Contracts/`, and
`Contracts.peerGroups` collects the independent-peer groups.
-/

namespace QuicTlsCheck
namespace Contracts

def groups : List CheckGroup := Config.groups ++ Mapping.groups

def peerGroups : List CheckGroup := Adapter.groups ++ Peer.groups

end Contracts
end QuicTlsCheck
