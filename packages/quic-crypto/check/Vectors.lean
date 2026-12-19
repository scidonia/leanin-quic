import Vectors.Hkdf
import Vectors.Aead
import Vectors.HeaderBlock
import Vectors.Random
import Vectors.Adapter

/-!
# Registered vector check groups

`Vectors.groups` collects the check groups under `check/Vectors/`: HKDF, AEAD,
header-protection blocks, OS random bytes, and the `Quic.CryptoPrimitives` adapter vectors.
-/

namespace QuicCryptoCheck
namespace Vectors

def groups : List CheckGroup :=
  Hkdf.groups ++ Aead.groups ++ HeaderBlock.groups ++ Random.groups ++ Adapter.groups

end Vectors
end QuicCryptoCheck
