import QuicCrypto
import Check
import Vectors.Support

/-!
# OS random-byte check vectors

Zero-length, one-byte, and 32-byte requests succeed with the requested length, and a request
above `2^31 - 1` is refused with `RandomError.invalidOutputLength` beside a valid 32-byte
control. The `entropyUnavailable` branch depends on an OpenSSL entropy failure and is not
deterministically triggerable here.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace Random

open Quic
open Support

private def expectSize (label : String) (expected length : Nat) : IOCheckCase :=
  checkIO label do
    match ← QuicCrypto.randomBytes length with
    | .ok bytes =>
        if bytes.length == expected then
          pure (.ok ())
        else
          pure (.error s!"expected {expected} bytes, observed {bytes.length}")
    | .error err =>
        pure (.error s!"expected ok length {expected}, observed error:{reprStr err}")

private def expectError (label : String) (expected : QuicCrypto.RandomError)
    (length : Nat) : IOCheckCase :=
  checkIO label do
    match ← QuicCrypto.randomBytes length with
    | .ok bytes =>
        pure (.error s!"expected error:{reprStr expected}, observed ok length {bytes.length}")
    | .error err =>
        if err == expected then
          pure (.ok ())
        else
          pure (.error s!"expected error:{reprStr expected}, observed error:{reprStr err}")

def groups : List CheckGroup :=
  [ { name := "random/bytes"
      cases := []
      ioCases :=
        [ expectSize "zero-length" 0 0
        , expectSize "length-1" 1 1
        , expectSize "control-length-32" 32 32
        , expectError "over-limit-2^31" .invalidOutputLength (2 ^ 31)
        ] } ]

end Random
end Vectors
end QuicCryptoCheck
