import Quic.PacketNumber

set_option maxHeartbeats 1000000

/-!
# Packet number theorem

`decodePacketNumber_encode` states that truncating a full packet number to 1..4 bytes and
reconstructing it with RFC 9000 §17.1 / Appendix A.3 recovers the full packet number whenever it
lies within the permitted half-window above the largest received packet number.
-/

namespace Quic

theorem decodePacketNumber_encode
    (largest full numBytes : Nat)
    (hbytes : 1 ≤ numBytes ∧ numBytes ≤ 4)
    (hfull : full < 2 ^ 62)
    (hdist : largest < full)
    (hwindow : full - largest ≤ 2 ^ (8 * numBytes - 1)) :
    decodePacketNumber largest (encodePacketNumber full numBytes) numBytes = full := by
  have hexp : (largest + 1) % 2 ^ 62 = largest + 1 := Nat.mod_eq_of_lt (by omega)
  have hcases : numBytes = 1 ∨ numBytes = 2 ∨ numBytes = 3 ∨ numBytes = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp at hwindow <;>
    simp [decodePacketNumber, encodePacketNumber, hexp] <;>
    (split
     · omega
     · split <;> omega)

example :
    (1 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 4 ∧ (1 : Nat) < 2 ^ 62 ∧ (0 : Nat) < 1 ∧
      (1 : Nat) - 0 ≤ 2 ^ (8 * 1 - 1) ∧
      decodePacketNumber 0 (encodePacketNumber 1 1) 1 = 1 := by
  decide

#print axioms decodePacketNumber_encode

end Quic
