import Quic.Keys

set_option maxHeartbeats 1000000

/-!
# Packet protection key schedule theorems

`derivePacketKeys_lengths` states that a successful TLS-secret derivation validates the original
32-byte secret and produces key, IV, and header-protection key lengths matching the selected
RFC 9001 §5.1 algorithm. `deriveInitialKeys_spec` states that Initial keys are always
AES-128-GCM with 32-byte secrets and 16/12/16-byte key, IV, and hp key material (RFC 9001 §5.2).
`updateKeys_hpKey` states that a key update preserves the header-protection key and algorithm
(RFC 9001 §5.4, §6).
-/

namespace Quic

private def witnessPrimitives : CryptoPrimitives where
  hkdfExtract := fun _ _ => .ok (List.replicate 32 0)
  hkdfExpandLabel := fun _ _ n => .ok (List.replicate n 0)
  aeadSeal := fun _ _ _ _ _ => .ok []
  aeadOpen := fun _ _ _ _ _ => .ok []
  headerMask := fun _ _ _ => .ok (List.replicate 5 0)
  randomBytes := fun _ => pure (.ok [])

private theorem deriveKeyIv_spec (prim : CryptoPrimitives) (alg : AeadAlgorithm)
    (secret keyOut ivOut : Bytes)
    (h : deriveKeyIv prim alg secret = .ok (keyOut, ivOut)) :
    secret.length = 32 ∧ keyOut.length = alg.keyLength ∧ ivOut.length = alg.ivLength := by
  unfold deriveKeyIv at h
  by_cases hs : secret.length ≠ secretLength
  · simp [hs] at h
  · simp only [hs, ite_false] at h
    cases hk : prim.hkdfExpandLabel secret "quic key" alg.keyLength with
    | error e => simp [hk] at h
    | ok key =>
        simp only [hk] at h
        by_cases hkl : key.length ≠ alg.keyLength
        · simp [hkl] at h
        · simp only [hkl, ite_false] at h
          cases hi : prim.hkdfExpandLabel secret "quic iv" alg.ivLength with
          | error e => simp [hi] at h
          | ok iv =>
              simp only [hi] at h
              by_cases hil : iv.length ≠ alg.ivLength
              · simp [hil] at h
              · simp only [hil, ite_false] at h
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨?_, ?_, ?_⟩
                · have hseq : secret.length = secretLength :=
                    Classical.byContradiction (fun hne => hs hne)
                  simpa [secretLength] using hseq
                · exact Classical.byContradiction (fun hne => hkl hne)
                · exact Classical.byContradiction (fun hne => hil hne)

/-- A successful TLS-secret derivation returns material sized for the selected algorithm. -/
theorem derivePacketKeys_lengths
    (prim : CryptoPrimitives) (alg : AeadAlgorithm) (secret : Bytes)
    (keys : PacketKeys)
    (h : derivePacketKeys prim alg secret = .ok keys) :
    keys.algorithm = alg ∧ keys.secret = secret ∧ keys.secret.length = 32 ∧
      keys.key.length = alg.keyLength ∧ keys.iv.length = alg.ivLength ∧
      keys.hpKey.length = alg.hpKeyLength := by
  unfold derivePacketKeys at h
  cases hki : deriveKeyIv prim alg secret with
  | error e => simp [hki] at h
  | ok pair =>
      rcases pair with ⟨key, iv⟩
      simp only [hki] at h
      cases hh : prim.hkdfExpandLabel secret "quic hp" alg.hpKeyLength with
      | error e => simp [hh] at h
      | ok hpKey =>
          simp only [hh] at h
          by_cases hhl : hpKey.length ≠ alg.hpKeyLength
          · simp [hhl] at h
          · simp only [hhl, ite_false] at h
            simp only [Except.ok.injEq] at h
            subst h
            have hspec := deriveKeyIv_spec prim alg secret key iv hki
            rcases hspec with ⟨hsec, hkey, hiv⟩
            exact ⟨rfl, rfl, hsec, hkey, hiv,
              Classical.byContradiction (fun hne => hhl hne)⟩

/-- Successful Initial key derivation always yields AES-128-GCM with fixed key sizes. -/
theorem deriveInitialKeys_spec
    (prim : CryptoPrimitives) (dcid : Bytes) (dir : Direction)
    (keys : PacketKeys)
    (h : deriveInitialKeys prim dcid dir = .ok keys) :
    keys.algorithm = .aes128Gcm ∧ keys.secret.length = 32 ∧
      keys.key.length = 16 ∧ keys.iv.length = 12 ∧ keys.hpKey.length = 16 := by
  unfold deriveInitialKeys at h
  cases hd : initialDirectionSecret prim dcid dir with
  | error e => simp [hd] at h
  | ok secret =>
      simp only [hd] at h
      have hspec := derivePacketKeys_lengths prim .aes128Gcm secret keys h
      rcases hspec with ⟨halg, _hsecret_eq, hsec, hkey, hiv, hhp⟩
      refine ⟨halg, hsec, ?_, ?_, ?_⟩
      · simpa [AeadAlgorithm.keyLength] using hkey
      · simpa [AeadAlgorithm.ivLength] using hiv
      · simpa [AeadAlgorithm.hpKeyLength] using hhp

/-- A key update re-derives only the key and IV, preserving the hp key and algorithm. -/
theorem updateKeys_hpKey
    (prim : CryptoPrimitives) (keys keys' : PacketKeys)
    (h : updateKeys prim keys = .ok keys') :
    keys'.hpKey = keys.hpKey ∧ keys'.algorithm = keys.algorithm := by
  unfold updateKeys at h
  cases hku : prim.hkdfExpandLabel keys.secret "quic ku" secretLength with
  | error e => simp [hku] at h
  | ok secret =>
      simp only [hku] at h
      by_cases hs : secret.length ≠ secretLength
      · simp [hs] at h
      · simp only [hs, ite_false] at h
        cases hki : deriveKeyIv prim keys.algorithm secret with
        | error e => simp [hki] at h
        | ok pair =>
            rcases pair with ⟨key, iv⟩
            simp only [hki] at h
            simp only [Except.ok.injEq] at h
            subst h
            exact ⟨rfl, rfl⟩

example :
    let prim := witnessPrimitives
    let alg := AeadAlgorithm.aes128Gcm
    let secret : Bytes := List.replicate 32 (0 : UInt8)
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 0⟩
    derivePacketKeys prim alg secret = .ok keys ∧
      keys.algorithm = alg ∧ keys.secret = secret ∧ keys.secret.length = 32 ∧
      keys.key.length = alg.keyLength ∧ keys.iv.length = alg.ivLength ∧
      keys.hpKey.length = alg.hpKeyLength := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

example :
    let prim := witnessPrimitives
    let dcid : Bytes := []
    let dir := Direction.client
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 0⟩
    deriveInitialKeys prim dcid dir = .ok keys ∧
      keys.algorithm = .aes128Gcm ∧ keys.secret.length = 32 ∧
      keys.key.length = 16 ∧ keys.iv.length = 12 ∧ keys.hpKey.length = 16 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩

example :
    let prim := witnessPrimitives
    let keys : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 1,
      List.replicate 12 2, List.replicate 16 3⟩
    let keys' : PacketKeys := ⟨.aes128Gcm, List.replicate 32 0, List.replicate 16 0,
      List.replicate 12 0, List.replicate 16 3⟩
    updateKeys prim keys = .ok keys' ∧
      keys'.hpKey = keys.hpKey ∧ keys'.algorithm = keys.algorithm := by
  refine ⟨rfl, rfl, rfl⟩

#print axioms derivePacketKeys_lengths
#print axioms deriveInitialKeys_spec
#print axioms updateKeys_hpKey

end Quic
