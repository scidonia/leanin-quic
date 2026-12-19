import QuicCrypto
import Check
import Contracts.Support

/-!
# Header-protection block behavior

`QuicCrypto.aesEcbEncryptBlock` produces the FIPS-197 AES-128 and AES-256 ECB blocks and the
RFC 9001 Appendix A.2 header-mask prefix; `QuicCrypto.chacha20Block` produces the RFC 8439
section 2.3 block and the RFC 9001 Appendix A.5 header-mask prefix. Both refuse unsupported
key, block, and nonce lengths beside valid controls.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace HeaderBlock

open Quic
open QuicCryptoCheck.Contracts.Support

private def hb (s : String) : Bytes := hexBytes s

private def fipsKey128 : Bytes := hb "000102030405060708090a0b0c0d0e0f"
private def fipsKey256 : Bytes :=
  hb "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def fipsBlock : Bytes := hb "00112233445566778899aabbccddeeff"
private def fipsCipher128 : Bytes := hb "69c4e0d86a7b0430d8cdb78070b4c55a"
private def fipsCipher256 : Bytes := hb "8ea2b7ca516745bfeafc49904b496089"

private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"
private def a2Sample : Bytes := hb "d1b1c98dd7689fb8ec11d242b123dc9b"
private def a2Mask : Bytes := hb "437b9aec36"

private def chachaKey : Bytes :=
  hb "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def chachaNonce : Bytes := hb "000000090000004a00000000"
private def chachaBlockExpected : Bytes :=
  hb ("10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
      "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")

private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : Bytes := hb "aefefe7d03"

private def knownAnswerCases : List CheckCase :=
  let block128 := QuicCrypto.aesEcbEncryptBlock fipsKey128 fipsBlock
  let block256 := QuicCrypto.aesEcbEncryptBlock fipsKey256 fipsBlock
  let a2Block := QuicCrypto.aesEcbEncryptBlock a1ClientHp a2Sample
  let chachaResult := QuicCrypto.chacha20Block chachaKey chachaNonce 1
  let maskCounter := littleEndian32 a5Sample
  let maskNonce := a5Sample.drop 4
  let maskResult := QuicCrypto.chacha20Block a5Hp maskNonce maskCounter
  [ checkResultEq "aes-ecb/fips197-c1" (.ok fipsCipher128) block128
  , checkEq "aes-ecb/fips197-c1/length" (some 16) (resultLength block128)
  , checkResultEq "aes-ecb/fips197-c3" (.ok fipsCipher256) block256
  , checkEq "aes-ecb/fips197-c3/length" (some 16) (resultLength block256)
  , checkEq "aes-ecb/a.2/block-length" (some 16) (resultLength a2Block)
  , checkEq "aes-ecb/a.2/mask-prefix" (some a2Mask) (resultTake a2Block 5)
  , checkResultEq "chacha20/rfc8439-2-3" (.ok chachaBlockExpected) chachaResult
  , checkEq "chacha20/rfc8439-2-3/length" (some 64) (resultLength chachaResult)
  , checkEq "chacha20/a.5/counter" (0x5cd55c5e : UInt32) maskCounter
  , checkEq "chacha20/a.5/nonce" (hb "41f69080575d7999c25a5bfb") maskNonce
  , checkEq "chacha20/a.5/block-length" (some 64) (resultLength maskResult)
  , checkEq "chacha20/a.5/mask-prefix" (some a5Mask) (resultTake maskResult 5)
  ]

private def malformedCases : List CheckCase :=
  [ checkResultEq "control/before/aes-ecb-128" (.ok fipsCipher128)
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 fipsBlock)
  , checkResultEq "control/before/chacha20-rfc8439" (.ok chachaBlockExpected)
      (QuicCrypto.chacha20Block chachaKey chachaNonce 1)
  , checkResultEq "aes-ecb/key-0" (.error .invalidKeyLength)
      (QuicCrypto.aesEcbEncryptBlock [] fipsBlock)
  , checkResultEq "aes-ecb/key-15" (.error .invalidKeyLength)
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 15 0) fipsBlock)
  , checkResultEq "aes-ecb/key-17" (.error .invalidKeyLength)
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 17 0) fipsBlock)
  , checkResultEq "aes-ecb/key-31" (.error .invalidKeyLength)
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 31 0) fipsBlock)
  , checkResultEq "aes-ecb/key-33" (.error .invalidKeyLength)
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 33 0) fipsBlock)
  , checkResultEq "aes-ecb/block-0" (.error .invalidSampleLength)
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 [])
  , checkResultEq "aes-ecb/block-15" (.error .invalidSampleLength)
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 (sliceBytes fipsBlock 0 15))
  , checkResultEq "aes-ecb/block-17" (.error .invalidSampleLength)
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 (fipsBlock ++ repeatByte 1 0))
  , checkResultEq "control/after-aes-ecb-refusals" (.ok fipsCipher256)
      (QuicCrypto.aesEcbEncryptBlock fipsKey256 fipsBlock)
  , checkResultEq "chacha20/key-0" (.error .invalidKeyLength)
      (QuicCrypto.chacha20Block [] chachaNonce 1)
  , checkResultEq "chacha20/key-16" (.error .invalidKeyLength)
      (QuicCrypto.chacha20Block (repeatByte 16 0) chachaNonce 1)
  , checkResultEq "chacha20/key-31" (.error .invalidKeyLength)
      (QuicCrypto.chacha20Block (repeatByte 31 0) chachaNonce 1)
  , checkResultEq "chacha20/key-33" (.error .invalidKeyLength)
      (QuicCrypto.chacha20Block (repeatByte 33 0) chachaNonce 1)
  , checkResultEq "chacha20/nonce-0" (.error .invalidIvLength)
      (QuicCrypto.chacha20Block chachaKey [] 1)
  , checkResultEq "chacha20/nonce-11" (.error .invalidIvLength)
      (QuicCrypto.chacha20Block chachaKey (sliceBytes chachaNonce 0 11) 1)
  , checkResultEq "chacha20/nonce-13" (.error .invalidIvLength)
      (QuicCrypto.chacha20Block chachaKey (chachaNonce ++ repeatByte 1 0) 1)
  , checkResultEq "control/after/chacha20-rfc8439" (.ok chachaBlockExpected)
      (QuicCrypto.chacha20Block chachaKey chachaNonce 1)
  , checkResultEq "control/after/aes-ecb-128" (.ok fipsCipher128)
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 fipsBlock)
  ]

def headerBlockCases : List CheckCase := knownAnswerCases ++ malformedCases

def groups : List CheckGroup :=
  [ { name := "contract/hp1", cases := headerBlockCases } ]

end HeaderBlock
end Contracts
end QuicCryptoCheck
