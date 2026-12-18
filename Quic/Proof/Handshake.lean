import Quic.Handshake

/-!
# Handshake seam invariants

`outputList_mem_iff` states that the seam's outgoing-message extraction returns exactly the
output events of the event list, preserving phase/data attribution and not inventing or
dropping output entries. `secretList_mem_iff` states that the seam exports exactly the supplied
traffic secrets with their phase/direction/suite payload and no extra secrets.
-/

namespace Quic

/-- `outputList` contains exactly the output events of the original event list. -/
theorem outputList_mem_iff (events : List HandshakeEvent) (pair : TlsPhase × Bytes) :
    pair ∈ HandshakeEvent.outputList events ↔
      HandshakeEvent.output pair.1 pair.2 ∈ events := by
  induction events with
  | nil => simp [HandshakeEvent.outputList]
  | cons event rest ih =>
      cases event with
      | output phase data =>
          simp only [HandshakeEvent.outputList, List.mem_cons]
          rw [ih]
          rcases pair with ⟨p, d⟩
          simp
      | secret ts =>
          simp [HandshakeEvent.outputList, ih]
      | complete c =>
          simp [HandshakeEvent.outputList, ih]

/-- `secretList` contains exactly the secret events of the original event list. -/
theorem secretList_mem_iff (events : List HandshakeEvent) (ts : TrafficSecret) :
    ts ∈ HandshakeEvent.secretList events ↔ HandshakeEvent.secret ts ∈ events := by
  induction events with
  | nil => simp [HandshakeEvent.secretList]
  | cons event rest ih =>
      cases event with
      | output phase data =>
          simp [HandshakeEvent.secretList, ih]
      | secret trafficSecret =>
          simp [HandshakeEvent.secretList, ih]
      | complete c =>
          simp [HandshakeEvent.secretList, ih]

example :
    let events : List HandshakeEvent := [HandshakeEvent.output .plaintext [0x01]]
    let pair : TlsPhase × Bytes := (.plaintext, [0x01])
    pair ∈ HandshakeEvent.outputList events ∧
      HandshakeEvent.output pair.1 pair.2 ∈ events := by
  simp [HandshakeEvent.outputList]

example :
    let w : TrafficSecret :=
      { phase := .handshake, direction := .client, suite := .aes128GcmSha256,
        secret := List.replicate 32 0 }
    let events : List HandshakeEvent := [HandshakeEvent.secret w]
    let pair : TlsPhase × Bytes := (.application, [0x02])
    pair ∉ HandshakeEvent.outputList events ∧
      HandshakeEvent.output pair.1 pair.2 ∉ events := by
  simp [HandshakeEvent.outputList]

example :
    let ws : TrafficSecret :=
      { phase := .handshake, direction := .client, suite := .aes128GcmSha256,
        secret := List.replicate 32 0 }
    let events : List HandshakeEvent := [HandshakeEvent.secret ws]
    ws ∈ HandshakeEvent.secretList events ∧ HandshakeEvent.secret ws ∈ events := by
  simp [HandshakeEvent.secretList]

example :
    let events : List HandshakeEvent := [HandshakeEvent.output .plaintext [0x01]]
    HandshakeEvent.secretList events = [] := rfl

#print axioms outputList_mem_iff
#print axioms secretList_mem_iff

end Quic
