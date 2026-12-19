import QuicCrypto
import Check
import Contracts.Support

/-!
# OS random-byte behavior

`QuicCrypto.randomBytes` returns empty bytes for a zero-length request, returns the requested
number of bytes for positive valid lengths, and refuses a request above `2^31 - 1` with
`RandomError.invalidOutputLength`. The entropy-failure branch depends on an OpenSSL entropy
failure and is not deterministically triggerable.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace Random

open Quic

private def expectOkExact (label : String) (expected : Bytes) (length : Nat) :
    IOCheckCase :=
  checkIO label do
    match ← QuicCrypto.randomBytes length with
    | .ok bytes =>
        if bytes == expected then
          pure (.ok ())
        else
          pure (.error s!"expected ok {reprStr expected}, observed ok {reprStr bytes}")
    | .error err =>
        pure (.error s!"expected ok {reprStr expected}, observed error:{reprStr err}")

private def expectOkLength (label : String) (expectedLength length : Nat) :
    IOCheckCase :=
  checkIO label do
    match ← QuicCrypto.randomBytes length with
    | .ok bytes =>
        if bytes.length == expectedLength then
          pure (.ok ())
        else
          pure (.error s!"expected ok length {expectedLength}, observed {bytes.length}")
    | .error err =>
        pure (.error s!"expected ok length {expectedLength}, observed error:{reprStr err}")

private def expectError (label : String) (expected : QuicCrypto.RandomError)
    (length : Nat) : IOCheckCase :=
  checkIO label do
    match ← QuicCrypto.randomBytes length with
    | .ok bytes =>
        pure (.error s!"expected error {reprStr expected}, observed ok length {bytes.length}")
    | .error err =>
        if err == expected then
          pure (.ok ())
        else
          pure (.error s!"expected error {reprStr expected}, observed error:{reprStr err}")

def randomCases : List IOCheckCase :=
  [ expectOkExact "zero-length" [] 0
  , expectOkLength "one-byte" 1 1
  , expectOkLength "thirty-two-bytes" 32 32
  , expectError "reject-2^31" QuicCrypto.RandomError.invalidOutputLength (2 ^ 31)
  , expectOkLength "control-32-after-refusal" 32 32
  ]

def groups : List CheckGroup :=
  [ { name := "contract/rng1", cases := [], ioCases := randomCases } ]

end Random
end Contracts
end QuicCryptoCheck
