import Vectors.Hkdf
import Vectors.Aead
import Vectors.HeaderBlock
import Vectors.Random

/-!
# Registered vector check groups

`Vectors.groups` collects the check groups under `check/Vectors/`: HKDF, AEAD,
header-protection blocks, and OS random bytes.
-/

namespace QuicCryptoCheck
namespace Vectors

def groups : List CheckGroup :=
  Hkdf.groups ++ Aead.groups ++ HeaderBlock.groups ++ Random.groups

end Vectors
end QuicCryptoCheck
