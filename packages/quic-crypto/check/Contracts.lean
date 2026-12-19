import Check
import Contracts.Hkdf
import Contracts.Aead
import Contracts.HeaderBlock
import Contracts.Random

/-!
# Public-API behavior groups

`Contracts.groups` collects the behavior groups under `check/Contracts/`.
-/

namespace QuicCryptoCheck
namespace Contracts

def groups : List CheckGroup :=
  Hkdf.groups ++ Aead.groups ++ HeaderBlock.groups ++ Random.groups

end Contracts
end QuicCryptoCheck
