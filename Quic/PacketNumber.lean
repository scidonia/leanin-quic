/-!
# Packet number encoding and reconstruction (RFC 9000 §17.1, Appendix A.2–A.3)

Packet numbers are truncated to the low 1 to 4 bytes on the wire and reconstructed from the
largest packet number received so far by choosing the candidate within the half-window around the
next expected packet number. The half-window rule applies within the 1–4-byte width cap: the
half-window is `2^(8 * width - 1)` with `width` clamped to 1..4, so it never exceeds `2^31`
regardless of how many packet numbers are unacknowledged, and a full packet number outside that
window cannot be reconstructed from a 1–4-byte wire field. The three functions here are total,
pure `Nat` functions:

* `packetNumberLength` selects the encoded width from the number of contiguous unacknowledged
  packet numbers (Appendix A.2).
* `encodePacketNumber` truncates a full packet number to the selected width.
* `decodePacketNumber` reconstructs a full packet number with the Appendix A.3 window rules.

Because the API returns `Nat` rather than `Except`, out-of-range inputs are bounded as specified:
widths are clamped to 1..4 bytes, truncated values are masked to the selected width, and the
expected packet number is reduced modulo `2^62`, so `encodePacketNumber` is below `2^32` and
`decodePacketNumber` is below `2^62`.
-/

namespace Quic

/-- Select the packet-number encoding width in bytes (RFC 9000 §17.1 / Appendix A.2).

With no largest acknowledged packet, `numUnacked` is `full + 1`; otherwise it is
`full - largestAcked` (saturating at 0). The width is the smallest of 1, 2, 3 or 4 bytes whose
half-window `2^(8 * width - 1)` is at least `numUnacked`, so the sender always chooses a width
that covers the unacknowledged range. The result is always in `1..4`. -/
def packetNumberLength (full : Nat) (largestAcked : Option Nat) : Nat :=
  let numUnacked := match largestAcked with
    | none => full + 1
    | some largest => full - largest
  if numUnacked ≤ 2 ^ 7 then 1
  else if numUnacked ≤ 2 ^ 15 then 2
  else if numUnacked ≤ 2 ^ 23 then 3
  else 4

/-- Truncate a full packet number to `numBytes` low bytes (RFC 9000 Appendix A.2).

The width is clamped to the valid 1..4-byte range, so the result is always below `2^32`. -/
def encodePacketNumber (full numBytes : Nat) : Nat :=
  let width := min 4 (max 1 numBytes)
  full % 2 ^ (8 * width)

/-- Reconstruct a full packet number from the largest received packet number, the truncated
packet-number field and its encoded width (RFC 9000 Appendix A.3).

The candidate is `(expected & ~pn_mask) | (truncated & pn_mask)`. Candidates at or below
`expected - pn_hwin` are moved up by `pn_win`, and candidates above `expected + pn_hwin` are
moved down by `pn_win`; the guards keep `candidate + pn_win` below `2^62` and prevent underflow
when subtracting `pn_win`. Widths are clamped to the 1–4-byte range, so the half-window
`pn_hwin = 2^(8 * width - 1)` is at most `2^31`; `truncated` is masked to the width, and
`expected = (largest + 1) mod 2^62`; the result is always below `2^62`. -/
def decodePacketNumber (largest truncated numBytes : Nat) : Nat :=
  let width := min 4 (max 1 numBytes)
  let pnWin := 2 ^ (8 * width)
  let pnHwin := 2 ^ (8 * width - 1)
  let expected := (largest + 1) % 2 ^ 62
  let base := expected - expected % pnWin
  let candidate := base + truncated % pnWin
  if candidate + pnHwin ≤ expected ∧ candidate < 2 ^ 62 - pnWin then
    candidate + pnWin
  else if candidate > expected + pnHwin ∧ candidate ≥ pnWin then
    candidate - pnWin
  else
    candidate

end Quic
