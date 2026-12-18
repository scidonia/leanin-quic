import Quic.Tls

/-!
# RFC 9001 TLS binding mapping invariants

`mapCryptoOutput_spec` states that a successful output mapping assigns each TLS phase to its
QUIC level and CRYPTO stream with unchanged bytes. `mapSecret_spec` states that installing a
traffic secret enforces the cipher-suite allowlist, rejects plaintext and early phases, and
derives packet keys under the negotiated suite's AEAD algorithm. `decodePeerTransportParameters_none`
and `decodePeerTransportParameters_success` state the mandatory 0x39 presence rule and the
structural decode of present payloads. `closeErrorCode_alert` and `closeErrorCode_keyUpdate`
state the CRYPTO_ERROR and KeyUpdate close codes. `initiateKeyUpdate_spec` states the 1-RTT,
confirmation, acknowledgment, phase-toggle, counter-reset, and hp-preservation rules, and
`processEvents_complete_requires_extension` states that a completed event stream always carries
peer transport parameters.
-/

namespace Quic

private def witnessPrimitives : CryptoPrimitives where
  hkdfExtract := fun _ _ => .ok (List.replicate 32 0)
  hkdfExpandLabel := fun _ _ n => .ok (List.replicate n 0)
  aeadSeal := fun _ _ _ _ _ => .ok []
  aeadOpen := fun _ _ _ _ _ => .ok []
  headerMask := fun _ _ _ => .ok (List.replicate 5 0)

private theorem derivePacketKeys_fields (prim : CryptoPrimitives) (alg : AeadAlgorithm)
    (secret : Bytes) (keys : PacketKeys)
    (h : derivePacketKeys prim alg secret = .ok keys) :
    keys.algorithm = alg ∧ keys.secret = secret := by
  unfold derivePacketKeys at h
  cases hd : deriveKeyIv prim alg secret with
  | error e => simp [hd] at h
  | ok pair =>
      rcases pair with ⟨key, iv⟩
      simp only [hd] at h
      cases hh : prim.hkdfExpandLabel secret "quic hp" alg.hpKeyLength with
      | error e => simp [hh] at h
      | ok hpKey =>
          simp only [hh] at h
          by_cases hlen : hpKey.length ≠ alg.hpKeyLength
          · simp [hlen] at h
          · simp only [hlen, ite_false] at h
            simp only [Except.ok.injEq] at h
            subst h
            exact ⟨rfl, rfl⟩

private theorem updateKeys_fields (prim : CryptoPrimitives) (keys keys' : PacketKeys)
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

private theorem startKeyUpdate_fields (prim : CryptoPrimitives) (s s' : PacketSendState)
    (h : startKeyUpdate prim s = .ok s') :
    s'.phase = !s.phase ∧ s'.encrypted = 0 ∧
      s'.keys.hpKey = s.keys.hpKey ∧ s'.keys.algorithm = s.keys.algorithm := by
  unfold startKeyUpdate at h
  cases hku : updateKeys prim s.keys with
  | error e => simp [hku] at h
  | ok keys =>
      simp only [hku] at h
      simp only [Except.ok.injEq] at h
      have hst : s' = { s with keys := keys, phase := !s.phase, encrypted := 0 } := h.symm
      rw [hst]
      have hkeep := updateKeys_fields prim s.keys keys hku
      rcases hkeep with ⟨hhp, halg⟩
      exact ⟨rfl, rfl, hhp, halg⟩

/-- A successful output mapping assigns the phase's level and CRYPTO stream with the original
bytes. -/
theorem mapCryptoOutput_spec (phase : TlsPhase) (data : Bytes) (write : CryptoWrite)
    (h : mapCryptoOutput phase data = .ok write) :
    write.phase = phase ∧ phaseCryptoStream phase = some write.stream ∧
      write.level = phaseLevel phase ∧ write.data = data := by
  unfold mapCryptoOutput at h
  cases hs : phaseCryptoStream phase with
  | none => simp [hs] at h
  | some stream =>
      simp only [hs, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- A successful secret installation enforces the allowlist, rejects plaintext and early
phases, and derives packet keys under the suite's algorithm. -/
theorem mapSecret_spec (prim : CryptoPrimitives) (ts : TrafficSecret)
    (installed : InstalledKeys)
    (h : mapSecret prim ts = .ok installed) :
    cipherSuiteAllowed ts.suite = true ∧
      (ts.phase = .handshake ∨ ts.phase = .application) ∧
      installed.phase = ts.phase ∧
      installed.level = phaseLevel ts.phase ∧
      installed.direction = ts.direction ∧
      installed.suite = ts.suite ∧
      installed.keys.secret = ts.secret ∧
      ∃ alg : AeadAlgorithm, cipherSuiteAead ts.suite = some alg ∧
        installed.keys.algorithm = alg := by
  unfold mapSecret at h
  by_cases hallowed : cipherSuiteAllowed ts.suite = true
  · rw [ite_eq_left hallowed] at h
    cases hp : ts.phase with
    | plaintext => simp [hp] at h
    | early => simp [hp] at h
    | handshake =>
        simp only [hp] at h
        cases ha : cipherSuiteAead ts.suite with
        | none => simp [ha] at h
        | some alg =>
            simp only [ha] at h
            cases hd : derivePacketKeys prim alg ts.secret with
            | error e => simp [hd] at h
            | ok keys =>
                simp only [hd, Except.ok.injEq] at h
                subst h
                have hfields := derivePacketKeys_fields prim alg ts.secret keys hd
                rcases hfields with ⟨halg, hsec⟩
                exact ⟨hallowed, Or.inl rfl, rfl, rfl, rfl, rfl, hsec,
                  ⟨alg, rfl, halg⟩⟩
    | application =>
        simp only [hp] at h
        cases ha : cipherSuiteAead ts.suite with
        | none => simp [ha] at h
        | some alg =>
            simp only [ha] at h
            cases hd : derivePacketKeys prim alg ts.secret with
            | error e => simp [hd] at h
            | ok keys =>
                simp only [hd, Except.ok.injEq] at h
                subst h
                have hfields := derivePacketKeys_fields prim alg ts.secret keys hd
                rcases hfields with ⟨halg, hsec⟩
                exact ⟨hallowed, Or.inr rfl, rfl, rfl, rfl, rfl, hsec,
                  ⟨alg, rfl, halg⟩⟩
  · have hfalse : cipherSuiteAllowed ts.suite = false := by
      cases hb : cipherSuiteAllowed ts.suite <;> simp_all
    simp [hfalse] at h

/-- An absent peer transport-parameters extension is refused. -/
theorem decodePeerTransportParameters_none
    (result : Except TlsError TransportParameters)
    (h : decodePeerTransportParameters none = result) :
    result = .error .missingTransportParametersExtension := by
  rw [← h]
  rfl

/-- A present peer transport-parameters payload decodes through the structural codec. -/
theorem decodePeerTransportParameters_success (payload : Bytes)
    (tp : TransportParameters)
    (h : decodePeerTransportParameters (some payload) = .ok tp) :
    decodeTransportParameters payload = .ok tp := by
  unfold decodePeerTransportParameters at h
  cases hd : decodeTransportParameters payload with
  | error e => simp [hd] at h
  | ok decoded =>
      simp only [hd, Except.ok.injEq] at h
      exact congrArg (fun x => Except.ok x) h

/-- Every TLS alert maps into the CRYPTO_ERROR range. -/
theorem closeErrorCode_alert (alert : UInt8) (code : Nat)
    (h : closeErrorCode (.handshake (.alert alert)) = code) :
    code = 0x0100 + alert.toNat := by
  rw [← h]
  rfl

/-- A TLS KeyUpdate message maps to QUIC close code 0x010a. -/
theorem closeErrorCode_keyUpdate (code : Nat)
    (h : closeErrorCode (.handshake .keyUpdate) = code) :
    code = 0x010a := by
  rw [← h]
  rfl

/-- A successful key update obeys the 1-RTT, confirmation, and acknowledgment rules, toggles the
key phase, resets the encrypted-packet counter, preserves the hp key and algorithm, and requires
fresh acknowledgment for the next update. -/
theorem initiateKeyUpdate_spec (prim : CryptoPrimitives) (level : EncryptionLevel)
    (st st' : KeyUpdateState) (send send' : PacketSendState)
    (h : initiateKeyUpdate prim level st send = .ok (st', send')) :
    level = .oneRtt ∧ st.confirmed = true ∧
      (st.updatesInitiated = 0 ∨ st.currentPhaseAcknowledged = true) ∧
      send'.phase = !send.phase ∧ send'.encrypted = 0 ∧
      send'.keys.hpKey = send.keys.hpKey ∧ send'.keys.algorithm = send.keys.algorithm ∧
      st'.confirmed = st.confirmed ∧
      st'.updatesInitiated = st.updatesInitiated + 1 ∧
      st'.currentPhaseAcknowledged = false := by
  unfold initiateKeyUpdate at h
  cases level with
  | initial => simp at h
  | zeroRtt => simp at h
  | handshake => simp at h
  | oneRtt =>
      by_cases hconf : st.confirmed = true
      · rw [ite_eq_left hconf] at h
        by_cases hperm : st.updatesInitiated = 0 ∨ st.currentPhaseAcknowledged = true
        · rw [ite_eq_left hperm] at h
          cases hku : startKeyUpdate prim send with
          | error e => simp [hku] at h
          | ok updated =>
              simp only [hku, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hst, hsend⟩
              subst hst
              subst hsend
              have hfields := startKeyUpdate_fields prim send updated hku
              rcases hfields with ⟨hphase, henc, hhp, halg⟩
              exact ⟨rfl, hconf, hperm, hphase, henc, hhp, halg, rfl, rfl, rfl⟩
        · rw [ite_eq_right hperm] at h
          simp at h
      · have hfalse : st.confirmed = false := by
          cases hb : st.confirmed <;> simp_all
        rw [ite_eq_right (by simp [hfalse])] at h
        simp at h

private theorem applyEvent_ne_none (config : TlsConfig) (prim : CryptoPrimitives)
    (result : TlsResult) (event : HandshakeEvent) (next : TlsResult)
    (h : applyEvent config prim result event = .ok next)
    (hinv : result.complete = true → result.peerTransportParameters ≠ none)
    (hcomp : next.complete = true) :
    next.peerTransportParameters ≠ none := by
  cases event with
  | output phase data =>
      unfold applyEvent at h
      cases hmo : mapCryptoOutput phase data with
      | error e => simp [hmo] at h
      | ok write =>
          simp only [hmo, Except.ok.injEq] at h
          subst h
          exact hinv hcomp
  | secret trafficSecret =>
      unfold applyEvent at h
      cases hms : mapSecret prim trafficSecret with
      | error e => simp [hms] at h
      | ok installed =>
          simp only [hms, Except.ok.injEq] at h
          subst h
          exact hinv hcomp
  | complete completion =>
      unfold applyEvent at h
      cases hdec : decodePeerTransportParameters completion.peerTransportParameters with
      | error e => simp [hdec] at h
      | ok tp =>
          by_cases halpn : alpnMatches config.alpnProtocols completion.selectedAlpn = true
          · simp only [hdec, halpn, ↓reduceIte, Except.ok.injEq] at h
            subst h
            simp
          · have hfalse : alpnMatches config.alpnProtocols completion.selectedAlpn = false := by
              cases hb : alpnMatches config.alpnProtocols completion.selectedAlpn <;> simp_all
            simp [hdec, hfalse] at h

private theorem processEventsAux_ne_none (config : TlsConfig) (prim : CryptoPrimitives)
    (events : List HandshakeEvent) (result result' : TlsResult)
    (h : processEventsAux config prim events result = .ok result')
    (hinv : result.complete = true → result.peerTransportParameters ≠ none) :
    result'.complete = true → result'.peerTransportParameters ≠ none := by
  induction events generalizing result with
  | nil =>
      simp only [processEventsAux, Except.ok.injEq] at h
      subst h
      exact hinv
  | cons event rest ih =>
      simp only [processEventsAux] at h
      cases ha : applyEvent config prim result event with
      | error e => simp [ha] at h
      | ok next =>
          simp only [ha] at h
          have hnext := applyEvent_ne_none config prim result event next ha hinv
          exact ih next h hnext

/-- A completed event stream always carries peer transport parameters. -/
theorem processEvents_complete_requires_extension (config : TlsConfig)
    (prim : CryptoPrimitives) (events : List HandshakeEvent) (result : TlsResult)
    (h : processEvents config prim events = .ok result)
    (hcomplete : result.complete = true) :
    result.peerTransportParameters ≠ none := by
  unfold processEvents at h
  apply processEventsAux_ne_none config prim events {} result h
  · intro h
    simp at h
  · exact hcomplete

example :
    let phase := TlsPhase.plaintext
    let data : Bytes := [0x01]
    let write : CryptoWrite := ⟨.plaintext, .initial, .initial, [0x01]⟩
    mapCryptoOutput phase data = .ok write ∧
      write.phase = phase ∧ phaseCryptoStream phase = some write.stream ∧
      write.level = phaseLevel phase ∧ write.data = data := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    mapCryptoOutput .early [0x01] = .error .cryptoInZeroRtt := rfl

example :
    let prim := witnessPrimitives
    let ts : TrafficSecret :=
      { phase := .handshake, direction := .client, suite := .aes128GcmSha256,
        secret := List.replicate 32 (0 : UInt8) }
    let installed : InstalledKeys :=
      { phase := .handshake, level := phaseLevel .handshake, direction := .client,
        suite := .aes128GcmSha256,
        keys := ⟨.aes128Gcm, List.replicate 32 (0 : UInt8), List.replicate 16 (0 : UInt8),
          List.replicate 12 (0 : UInt8), List.replicate 16 (0 : UInt8)⟩ }
    mapSecret prim ts = .ok installed ∧
      cipherSuiteAllowed ts.suite = true ∧
      (ts.phase = .handshake ∨ ts.phase = .application) ∧
      installed.phase = ts.phase ∧
      installed.level = phaseLevel ts.phase ∧
      installed.direction = ts.direction ∧
      installed.suite = ts.suite ∧
      installed.keys.secret = ts.secret ∧
      ∃ alg : AeadAlgorithm, cipherSuiteAead ts.suite = some alg ∧
        installed.keys.algorithm = alg := by
  refine ⟨rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
    ⟨.aes128Gcm, rfl, rfl⟩⟩

example :
    let result : Except TlsError TransportParameters :=
      .error .missingTransportParametersExtension
    decodePeerTransportParameters none = result ∧
      result = .error .missingTransportParametersExtension := by
  exact ⟨rfl, rfl⟩

example :
    let payload : Bytes := []
    let tp : TransportParameters := {}
    decodePeerTransportParameters (some payload) = .ok tp ∧
      decodeTransportParameters payload = .ok tp := by
  exact ⟨rfl, rfl⟩

example :
    closeErrorCode (.handshake (.alert 10)) = 0x010a ∧
      (0x010a : Nat) = 0x0100 + (10 : UInt8).toNat := by
  exact ⟨rfl, by decide⟩

example :
    closeErrorCode (.handshake .keyUpdate) = 0x010a := rfl

example :
    let prim := witnessPrimitives
    let keysWitness : PacketKeys :=
      { algorithm := .aes128Gcm, secret := List.replicate 32 (0x01 : UInt8),
        key := List.replicate 16 (0x02 : UInt8),
        iv := List.replicate 12 (0x03 : UInt8),
        hpKey := List.replicate 16 (0x04 : UInt8) }
    let keysAfter : PacketKeys :=
      { algorithm := .aes128Gcm, secret := List.replicate 32 (0 : UInt8),
        key := List.replicate 16 (0 : UInt8),
        iv := List.replicate 12 (0 : UInt8),
        hpKey := List.replicate 16 (0x04 : UInt8) }
    let st : KeyUpdateState :=
      { confirmed := true, updatesInitiated := 0, currentPhaseAcknowledged := false }
    let send : PacketSendState := { keys := keysWitness, phase := false, encrypted := 7 }
    let level : EncryptionLevel := .oneRtt
    let st' : KeyUpdateState :=
      { st with updatesInitiated := st.updatesInitiated + 1, currentPhaseAcknowledged := false }
    let send' : PacketSendState := { keys := keysAfter, phase := !send.phase, encrypted := 0 }
    initiateKeyUpdate prim level st send = .ok (st', send') ∧
      level = .oneRtt ∧ st.confirmed = true ∧
      (st.updatesInitiated = 0 ∨ st.currentPhaseAcknowledged = true) ∧
      send'.phase = !send.phase ∧ send'.encrypted = 0 ∧
      send'.keys.hpKey = send.keys.hpKey ∧ send'.keys.algorithm = send.keys.algorithm ∧
      st'.confirmed = st.confirmed ∧
      st'.updatesInitiated = st.updatesInitiated + 1 ∧
      st'.currentPhaseAcknowledged = false := by
  refine ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let config : TlsConfig :=
      { role := .client, localTransportParameters := {},
        offeredCipherSuites := allowedCipherSuites, alpnProtocols := [] }
    let prim := witnessPrimitives
    let events : List HandshakeEvent :=
      [ .complete { peerTransportParameters := some [], selectedAlpn := none } ]
    let result : TlsResult :=
      { complete := true, peerTransportParameters := some {}, selectedAlpn := none }
    processEvents config prim events = .ok result ∧
      result.complete = true ∧ result.peerTransportParameters ≠ none := by
  refine ⟨rfl, rfl, ?_⟩
  simp

#print axioms mapCryptoOutput_spec
#print axioms mapSecret_spec
#print axioms decodePeerTransportParameters_none
#print axioms decodePeerTransportParameters_success
#print axioms closeErrorCode_alert
#print axioms closeErrorCode_keyUpdate
#print axioms initiateKeyUpdate_spec
#print axioms processEvents_complete_requires_extension

end Quic
