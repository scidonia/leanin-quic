import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Connection-engine Retry fixture vectors

Retry Integrity Tag fixture vectors for `Quic.Connection.Engine`: a scenario-local tag helper
using the RFC 9001 §5.8 key and nonce over the pseudo-packet, validated against the RFC 9001
Appendix A.4 known-answer Retry packet, and the base Retry long-header codec round-trip beside
an accepted control.
-/

namespace QuicCheck
namespace Vectors
namespace ConnectionEngine
namespace Retry

open Quic
open QuicCheck
open QuicCheck.TestCrypto

/-! ## Scenario-local Retry Integrity Tag fixture helper -/

private def fixtureRetryKey : Bytes :=
  hexBytes "be0c690b9f66575a1d766b54e368c84e"

private def fixtureRetryNonce : Bytes :=
  hexBytes "461599d35d632bf2239825bb"

private def fixtureRetryPseudoPacket (odcid retryNoTag : Bytes) : Bytes :=
  [UInt8.ofNat odcid.length] ++ odcid ++ retryNoTag

private def fixtureRetryTag? (odcid retryNoTag : Bytes) : Option Bytes :=
  match testPrimitives.aeadSeal .aes128Gcm fixtureRetryKey fixtureRetryNonce
      (fixtureRetryPseudoPacket odcid retryNoTag) [] with
  | .ok tag => if tag.length = 16 then some tag else none
  | .error _ => none

/-! ## RFC 9001 Appendix A.4 known-answer fixture control -/

private def a4Od : Bytes := hexBytes "8394c8f03e515708"
private def a4RetryNoTag : Bytes :=
  hexBytes "ff000000010008f067a5502a4262b5746f6b656e"
private def a4RetryFull : Bytes :=
  hexBytes "ff000000010008f067a5502a4262b5746f6b656e04a265ba2eff4d829058fb3f0f2496ba"
private def a4RetryTag : Bytes :=
  hexBytes "04a265ba2eff4d829058fb3f0f2496ba"

private def fixtureCases : List CheckCase :=
  [ checkEq "a.4/fixture-tag" (some a4RetryTag) (fixtureRetryTag? a4Od a4RetryNoTag)
  , checkEq "a.4/fixture-tag-length" 16 a4RetryTag.length
  , checkEq "a.4/fixture-packet-split"
      (some (a4RetryNoTag, a4RetryTag))
      (if a4RetryFull.length = a4RetryNoTag.length + 16 then
         some (a4RetryFull.take a4RetryNoTag.length,
               a4RetryFull.drop a4RetryNoTag.length)
       else none)
  , checkEq "a.4/pseudo-length-byte" (some [UInt8.ofNat 8])
      (some ((fixtureRetryPseudoPacket a4Od a4RetryNoTag).take 1))
  ]

/-! ## Base Retry header codec vectors -/

private def longHeaderForRetry (dcid scid token tag : Bytes) : LongHeader :=
  { headerType := .retry
    version := 1
    dcid := dcid
    scid := scid
    token := token
    integrityTag := tag
    pnLength := 0
    packetNumber := 0
    payloadLength := 0 }

private def wireCases : List CheckCase :=
  let dcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
  let scid : Bytes := [0x15, 0x16, 0x17, 0x18]
  let token : Bytes := [0x74, 0x6f, 0x6b, 0x65, 0x6e]
  let noTag :=
    assembleRetry (longHeaderForRetry dcid scid token (List.replicate 16 (0 : UInt8)))
  let tag := fixtureRetryTag? dcid noTag
  let header := longHeaderForRetry dcid scid token (tag.getD [])
  let encoded := encodeLongHeader header []
  let encodedOk? :=
    match encoded with
    | .ok bytes => some bytes
    | .error _ => none
  let assembled := assembleRetry header
  let decoded :=
    match encoded with
    | .ok bytes => decodeLongHeader bytes
    | .error e => .error e
  [ checkEq "wire/tag-computed" (some true)
      (tag.map (fun t => decide (t.length = 16)))
  , checkEq "wire/encode-ok" (some true) (encodedOk?.map (fun _ => true))
  , checkEq "wire/encode-equals-assemble" (some true)
      (encodedOk?.map (fun bytes => bytes == assembled))
  , checkEq "wire/decode-header"
      (some (header, ([] : Bytes)))
      (match decoded with
       | .ok (h, body, _rest) => some (h, body)
       | .error _ => none)
  , checkEq "wire/assemble-framing" (some true)
      (some (decide (assembled ==
        [0xF0, 0x00, 0x00, 0x00, 0x01, 0x08] ++ dcid ++ [0x04] ++ scid
          ++ token ++ tag.getD [])))
  ]

def groups : List CheckGroup :=
  [ { name := "vector/connection-engine/retry-fixture", cases := fixtureCases }
  , { name := "vector/connection-engine/retry-wire", cases := wireCases }
  ]

end Retry
end ConnectionEngine
end Vectors
end QuicCheck
