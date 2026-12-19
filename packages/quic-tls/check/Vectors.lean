import Check
import Vectors.Config

/-!
# Registered vector check groups

`Vectors.groups` collects the check groups under `check/Vectors/`: configuration, cipher-suite
allowlist, transport-parameter encoding, and ALPN validation vectors.
-/

namespace QuicTlsCheck
namespace Vectors

def groups : List CheckGroup := Config.groups

end Vectors
end QuicTlsCheck
