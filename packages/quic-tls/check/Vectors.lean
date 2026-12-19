import Check
import Vectors.Config
import Vectors.Mapping

/-!
# Registered vector check groups

`Vectors.groups` collects the check groups under `check/Vectors/`: configuration, cipher-suite
allowlist, transport-parameter encoding, ALPN validation, and native event/error mapping
vectors.
-/

namespace QuicTlsCheck
namespace Vectors

def groups : List CheckGroup := Config.groups ++ Mapping.groups

end Vectors
end QuicTlsCheck
