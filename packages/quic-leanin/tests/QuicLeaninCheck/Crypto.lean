import Quic
import QuicLeaninCheck.Check

/-!
# Deterministic fake cryptographic primitives

A reversible, deterministic `Quic.CryptoPrimitives` implementation for carrier checks: an
FNV-style byte mixer expands seeds into fixed-length byte sequences, AEAD seal/open XORs with a
key-derived keystream and authenticates with a 16-byte derived tag, and the header mask derives
five bytes from the header-protection key and sample. No primitive reads a clock, OS, network,
or FFI source.
-/

namespace QuicLeaninCheck

open Quic

namespace FakeCrypto

private def asciiBytes (text : String) : Bytes :=
  text.toList.map (fun c => UInt8.ofNat c.toNat)

private def mix (hash : Nat) (byte : UInt8) : Nat :=
  (hash * 16777619 + byte.toNat + 1) % 4294967296

private def seedOf (parts : List Bytes) : Nat :=
  parts.foldl (fun acc part => part.foldl mix acc) 2166136261

private partial def expandFrom (state : Nat) : Nat → Bytes
  | 0 => []
  | n + 1 =>
      let next := (state * 1103515245 + 12345) % 4294967296
      let byte := UInt8.ofNat ((next / 65536) % 256)
      byte :: expandFrom next n

private def expand (seed : Nat) (length : Nat) : Bytes :=
  expandFrom ((seed * 22695477 + 1) % 4294967296) length

private def xorWith : Bytes → Bytes → Bytes
  | a :: as, b :: bs => (a ^^^ b) :: xorWith as bs
  | _, _ => []

private def splitTag (bytes : Bytes) : Option (Bytes × Bytes) :=
  if bytes.length < 16 then none
  else
    let bodyLength := bytes.length - 16
    some (bytes.take bodyLength, bytes.drop bodyLength)

private def hkdfExtract (salt ikm : Bytes) : Except CryptoError Bytes :=
  .ok (expand (seedOf [salt, ikm]) 32)

private def hkdfExpandLabel (secret : Bytes) (label : String) (length : Nat) :
    Except CryptoError Bytes :=
  if secret.length != 32 then .error .invalidSecretLength
  else .ok (expand (seedOf [secret, asciiBytes label]) length)

private def aeadSeal (alg : AeadAlgorithm) (key nonce aad plaintext : Bytes) :
    Except CryptoError Bytes :=
  if key.length != alg.keyLength then .error .invalidKeyLength
  else if nonce.length != alg.ivLength then .error .invalidIvLength
  else
    let stream := expand (seedOf [key, nonce, aad]) plaintext.length
    let body := xorWith plaintext stream
    let tag := expand (seedOf [key, nonce, aad, body]) 16
    .ok (body ++ tag)

private def aeadOpen (alg : AeadAlgorithm) (key nonce aad ciphertext : Bytes) :
    Except CryptoError Bytes :=
  if key.length != alg.keyLength then .error .invalidKeyLength
  else if nonce.length != alg.ivLength then .error .invalidIvLength
  else
    match splitTag ciphertext with
    | none => .error .authenticationFailed
    | some (body, tag) =>
        let expected := expand (seedOf [key, nonce, aad, body]) 16
        if tag != expected then .error .authenticationFailed
        else
          let stream := expand (seedOf [key, nonce, aad]) body.length
          .ok (xorWith body stream)

private def headerMask (alg : AeadAlgorithm) (hpKey sample : Bytes) :
    Except CryptoError Bytes :=
  if hpKey.length != alg.hpKeyLength then .error .invalidHpKeyLength
  else if sample.length != alg.sampleLength then .error .invalidSampleLength
  else .ok (expand (seedOf [hpKey, sample]) 5)

/-- The deterministic fake primitive set shared by the carrier checks. -/
def primitives : CryptoPrimitives where
  hkdfExtract := hkdfExtract
  hkdfExpandLabel := hkdfExpandLabel
  aeadSeal := aeadSeal
  aeadOpen := aeadOpen
  headerMask := headerMask

private def key : Bytes := List.replicate 16 (0x2a : UInt8)
private def nonce : Bytes := List.replicate 12 (0x17 : UInt8)
private def aad : Bytes := [0x43, 0x51, 0x55, 0x49, 0x43]
private def plaintext : Bytes := [0x63, 0x61, 0x72, 0x72, 0x69, 0x65, 0x72]
private def sample : Bytes := List.replicate 16 (0x91 : UInt8)

private def sealOpenRoundtrip : Bool :=
  match primitives.aeadSeal .aes128Gcm key nonce aad plaintext with
  | .error _ => false
  | .ok ciphertext =>
      match primitives.aeadOpen .aes128Gcm key nonce aad ciphertext with
      | .ok opened => opened == plaintext
      | .error _ => false

private def tamperRefused : Bool :=
  match primitives.aeadSeal .aes128Gcm key nonce aad plaintext with
  | .error _ => false
  | .ok ciphertext =>
      match ciphertext with
      | [] => false
      | first :: rest =>
          let corrupted := (first ^^^ 0x01) :: rest
          match primitives.aeadOpen .aes128Gcm key nonce aad corrupted with
          | .error .authenticationFailed => true
          | _ => false

private def hkdfShape : Bool :=
  match primitives.hkdfExtract aad key, primitives.hkdfExpandLabel (List.replicate 32 0) "quic key" 16 with
  | .ok extracted, .ok expanded => extracted.length == 32 && expanded.length == 16
  | _, _ => false

private def maskShape : Bool :=
  match primitives.headerMask .aes128Gcm key sample with
  | .ok mask => mask.length == 5
  | .error _ => false

end FakeCrypto

/-- The deterministic fake cryptographic primitives used by the carrier checks. -/
def fakeCrypto : CryptoPrimitives := FakeCrypto.primitives

def cryptoGroups : List CheckGroup :=
  [ { name := "fake-crypto"
      cases :=
        [ checkBool "AEAD seal/open roundtrip" FakeCrypto.sealOpenRoundtrip,
          checkBool "AEAD tampered ciphertext refused" FakeCrypto.tamperRefused,
          checkBool "HKDF extract/expand lengths" FakeCrypto.hkdfShape,
          checkBool "header mask length" FakeCrypto.maskShape ] } ]

end QuicLeaninCheck
