import Quic
import QuicCheck.Check

/-!
# Stream data check vectors

Check vectors for receive-side stream data reassembly and final-size consistency: out-of-order
ranges and gap filling, overlapping and duplicate retransmissions, contiguous-prefix monotonicity,
FIN final-size bookkeeping, data/FIN refusals beyond the receive limit or known final size,
RESET_STREAM agreement and conflict cases, and terminal reset refusal, with valid controls in the
same groups. STREAM frame consumption vectors cover `StreamId.toVarint` values, matching-stream
dispatch through `receiveData` including chained cases, wrong-stream and non-STREAM refusals, and
malformed STREAM wire bytes refused by the frame codec beside valid decode-and-consume controls.
-/

namespace QuicCheck
namespace Vectors
namespace StreamData

open Quic
open QuicCheck

private def rd (state : RecvState) (highestOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) (segments : List Segment)
    (contiguous : Nat) : RecvData :=
  { stream := { state, highestOffset, finalSize, maxData, resetCode },
    segments, contiguous }

private def seg (offset : Nat) (data : Bytes) : Segment :=
  { offset, data }

private def vr (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def fresh : RecvData := RecvData.initial 10

private def recvSteps (d : RecvData) :
    List (Nat × Bytes × Bool) → Except StreamError RecvData
  | [] => .ok d
  | (offset, data, fin) :: rest =>
      match RecvData.receiveData d offset data fin with
      | .ok d' => recvSteps d' rest
      | .error e => .error e

private def sid0 : StreamId := ⟨0, by decide⟩
private def sid4 : StreamId := ⟨4, by decide⟩

private inductive WireOutcome where
  | decodedRefused (e : CodecError)
  | consumed (d : RecvData) (rest : Bytes)
  | consumeRefused (e : StreamError)
  deriving Repr, DecidableEq, BEq

private def decodeThenConsume (sid : StreamId) (d : RecvData) (bs : Bytes) :
    WireOutcome :=
  match decodeFrame bs with
  | .error e => .decodedRefused e
  | .ok (f, rest) =>
      match RecvData.consumeFrame sid d f with
      | .ok d' => .consumed d' rest
      | .error e => .consumeRefused e

/-- Out-of-order ranges stay buffered with gaps, gap filling advances the contiguous prefix
monotonically, and overlapping or duplicate retransmissions are stored without regressing the
prefix, with exact-limit and zero-length valid controls. -/
def reassemblyCases : List CheckCase :=
  let dInOrder := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dGap := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dFilled1 := rd .recv 6 none 10 none [seg 0 [0xaa], seg 5 [0xcc]] 1
  let dFilled4 :=
    rd .recv 6 none 10 none
      [seg 0 [0xaa], seg 1 [0xbb, 0xcc, 0xdd], seg 5 [0xcc]] 4
  let dFilled6 :=
    rd .recv 6 none 10 none
      [seg 0 [0xaa], seg 1 [0xbb, 0xcc, 0xdd], seg 4 [0xee], seg 5 [0xcc]] 6
  [ checkEq "initial/structure" (rd .recv 0 none 10 none [] 0) (RecvData.initial 10)
  , checkEq "reassembly/in-order-2" (.ok dInOrder)
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] false)
  , checkEq "reassembly/out-of-order-high" (.ok dGap)
      (RecvData.receiveData fresh 5 [0xcc] false)
  , checkEq "reassembly/gap-0-to-1" (.ok dFilled1)
      (RecvData.receiveData dGap 0 [0xaa] false)
  , checkEq "reassembly/gap-1-to-4" (.ok dFilled4)
      (RecvData.receiveData dFilled1 1 [0xbb, 0xcc, 0xdd] false)
  , checkEq "reassembly/gap-4-to-6" (.ok dFilled6)
      (RecvData.receiveData dFilled4 4 [0xee] false)
  , checkEq "reassembly/gap-fill-sequence" (.ok dFilled6)
      (recvSteps fresh
        [(5, [0xcc], false), (0, [0xaa], false),
         (1, [0xbb, 0xcc, 0xdd], false), (4, [0xee], false)])
  , checkEq "reassembly/overlap-lower-preserves"
      (.ok (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb], seg 1 [0xbb]] 2))
      (RecvData.receiveData dInOrder 1 [0xbb] false)
  , checkEq "reassembly/overlap-extends"
      (.ok (rd .recv 3 none 10 none [seg 0 [0xaa, 0xbb], seg 1 [0xbb, 0xcc]] 3))
      (RecvData.receiveData dInOrder 1 [0xbb, 0xcc] false)
  , checkEq "reassembly/duplicate-stored"
      (.ok (rd .recv 2 none 10 none
        [seg 0 [0xaa, 0xbb], seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dInOrder 0 [0xaa, 0xbb] false)
  , checkEq "reassembly/zero-length-no-segment"
      (.ok (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dInOrder 2 [] false)
  -- Valid controls: zero-length at a fresh stream and exact-limit buffering.
  , checkEq "control/zero-length-fresh" (.ok (rd .recv 0 none 10 none [] 0))
      (RecvData.receiveData fresh 0 [] false)
  , checkEq "control/exact-limit"
      (.ok (rd .recv 2 none 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData (rd .recv 0 none 2 none [] 0) 0 [0xaa, 0xbb] false)
  ]

/-- FIN fixes the final size and enters Size Known; data or FIN beyond `maxData` or a known final
size is refused with the matching error and leaves no state, paired with exact-limit and
in-final-size valid controls. -/
def finalSizeCases : List CheckCase :=
  let dInOrder := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFin := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dOutOfOrder := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dSmallLimit := rd .recv 0 none 2 none [] 0
  [ checkEq "fin/fixes-final-size"
      (.ok (rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] true)
  , checkEq "fin/after-received-data"
      (.ok (rd .sizeKnown 3 (some 3) 10 none [seg 0 [0xaa, 0xbb], seg 2 [0xcc]] 3))
      (RecvData.receiveData dInOrder 2 [0xcc] true)
  , checkEq "fin/zero-length"
      (.ok (rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dInOrder 2 [] true)
  -- FIN or data beyond the receive limit refuses.
  , checkEq "limit/data-over-limit" (.error .flowControlExceeded)
      (RecvData.receiveData dSmallLimit 0 [0xaa, 0xbb, 0xcc] false)
  , checkEq "limit/fin-over-limit" (.error .flowControlExceeded)
      (RecvData.receiveData dSmallLimit 0 [0xaa, 0xbb, 0xcc] true)
  -- FIN below the highest offset already received refuses.
  , checkEq "fin/below-highest-offset" (.error .finalSizeMismatch)
      (RecvData.receiveData dOutOfOrder 2 [0xaa] true)
  -- Data or FIN beyond a known final size and conflicting FINs refuse.
  , checkEq "final-size/data-beyond-final" (.error .finalSizeMismatch)
      (RecvData.receiveData dFin 2 [0xcc] false)
  , checkEq "final-size/fin-beyond-final" (.error .finalSizeMismatch)
      (RecvData.receiveData dFin 2 [0xcc] true)
  , checkEq "final-size/conflicting-fin-smaller" (.error .finalSizeMismatch)
      (RecvData.receiveData dFin 0 [0xaa] true)
  -- Valid controls: exact-limit data or FIN, FIN at the highest offset, and in-final-size data.
  , checkEq "control/exact-limit-data"
      (.ok (rd .recv 2 none 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dSmallLimit 0 [0xaa, 0xbb] false)
  , checkEq "control/exact-limit-fin"
      (.ok (rd .sizeKnown 2 (some 2) 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dSmallLimit 0 [0xaa, 0xbb] true)
  , checkEq "control/fin-at-highest-offset"
      (.ok (rd .sizeKnown 6 (some 6) 10 none
        [seg 2 [0xaa, 0xbb, 0xcc, 0xdd], seg 5 [0xcc]] 0))
      (RecvData.receiveData dOutOfOrder 2 [0xaa, 0xbb, 0xcc, 0xdd] true)
  , checkEq "control/data-within-final-size"
      (.ok (rd .sizeKnown 2 (some 2) 10 none
        [seg 0 [0xaa], seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dFin 0 [0xaa] false)
  , checkEq "control/zero-final-size-fin"
      (.ok (rd .sizeKnown 0 (some 0) 10 none [] 0))
      (RecvData.receiveData fresh 0 [] true)
  ]

/-- RESET_STREAM agrees with any known final size, refuses conflicting or over-limit sizes, enters
terminal reset, clears buffered segments while preserving the contiguous prefix, and refuses all
later data or reset, with open-stream valid controls. -/
def resetCases : List CheckCase :=
  let code1 := vr 1 (by decide)
  let code2 := vr 2 (by decide)
  let dInOrder := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFin := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dOutOfOrder := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dSmallLimit := rd .recv 0 none 2 none [] 0
  let rst := rd .reset 2 (some 2) 10 (some code1) [] 2
  [ checkEq "reset/fresh"
      (.ok (rd .reset 0 (some 0) 10 (some code1) [] 0))
      (RecvData.receiveReset fresh code1 0)
  , checkEq "reset/clears-segments-preserves-contiguous"
      (.ok (rd .reset 2 (some 5) 10 (some code1) [] 2))
      (RecvData.receiveReset dInOrder code1 5)
  , checkEq "reset/agrees-with-fin"
      (.ok (rd .reset 2 (some 2) 10 (some code2) [] 2))
      (RecvData.receiveReset dFin code2 2)
  , checkEq "reset/conflicts-with-fin" (.error .finalSizeMismatch)
      (RecvData.receiveReset dFin code1 3)
  , checkEq "reset/below-highest-offset" (.error .finalSizeMismatch)
      (RecvData.receiveReset dOutOfOrder code1 5)
  , checkEq "reset/exceeds-limit" (.error .flowControlExceeded)
      (RecvData.receiveReset dSmallLimit code1 3)
  -- Terminal reset refuses all later data and reset.
  , checkEq "terminal-reset/data" (.error .invalidTransition)
      (RecvData.receiveData rst 0 [0xaa] false)
  , checkEq "terminal-reset/fin" (.error .invalidTransition)
      (RecvData.receiveData rst 0 [] true)
  , checkEq "terminal-reset/zero-length" (.error .invalidTransition)
      (RecvData.receiveData rst 0 [] false)
  , checkEq "terminal-reset/reset" (.error .invalidTransition)
      (RecvData.receiveReset rst code2 2)
  , checkEq "terminal-reset/chained-data" (.error .invalidTransition)
      (match RecvData.receiveReset fresh code1 0 with
       | .ok d' => RecvData.receiveData d' 0 [0xaa] false
       | .error e => .error e)
  , checkEq "terminal-reset/chained-reset" (.error .invalidTransition)
      (match RecvData.receiveReset fresh code1 0 with
       | .ok d' => RecvData.receiveReset d' code2 0
       | .error e => .error e)
  -- Valid controls: exact-limit reset, distinct code, and open streams still accept operations.
  , checkEq "control/reset-exact-limit"
      (.ok (rd .reset 0 (some 2) 2 (some code2) [] 0))
      (RecvData.receiveReset dSmallLimit code2 2)
  , checkEq "control/open-data-still-accepted"
      (.ok (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] false)
  , checkEq "control/open-reset-still-accepted"
      (.ok (rd .reset 0 (some 0) 10 (some code1) [] 0))
      (RecvData.receiveReset fresh code1 0)
  ]

/-- `StreamId.toVarint` maps each bounded stream-ID value to the matching `Varint`, including
the canonical varint length boundaries, and round-trips through the varint codec. -/
def toVarintCases : List CheckCase :=
  [ checkEq "toVarint/zero" (vr 0 (by decide))
      (StreamId.toVarint ⟨0, by decide⟩)
  , checkEq "toVarint/one" (vr 1 (by decide))
      (StreamId.toVarint ⟨1, by decide⟩)
  , checkEq "toVarint/four" (vr 4 (by decide))
      (StreamId.toVarint sid4)
  , checkEq "toVarint/two-byte-min" (vr 64 (by decide))
      (StreamId.toVarint ⟨64, by decide⟩)
  , checkEq "toVarint/two-byte-max" (vr 16383 (by decide))
      (StreamId.toVarint ⟨16383, by decide⟩)
  , checkEq "toVarint/four-byte-min" (vr 16384 (by decide))
      (StreamId.toVarint ⟨16384, by decide⟩)
  , checkEq "toVarint/eight-byte-min" (vr 1073741824 (by decide))
      (StreamId.toVarint ⟨1073741824, by decide⟩)
  , checkEq "toVarint/max" (vr (2 ^ 62 - 1) (by decide))
      (StreamId.toVarint ⟨2 ^ 62 - 1, by decide⟩)
  , checkEq "toVarint/encode-four" [0x04] (Varint.encode (StreamId.toVarint sid4))
  , checkEq "toVarint/roundtrip" (.ok (StreamId.toVarint sid4, []))
      (Varint.decode (Varint.encode (StreamId.toVarint sid4)))
  ]

/-- A STREAM frame for the matching stream ID applies its offset, FIN flag, and payload through
`RecvData.receiveData`, including chained receive/consume sequences and receive-side refusals;
frames for another stream ID and non-STREAM frame types refuse with `.invalidTransition`, paired
with matching-stream controls in the same group. -/
def consumeCases : List CheckCase :=
  let dOffset := rd .recv 3 none 10 none [seg 2 [0xcc]] 0
  let dFilled :=
    rd .recv 3 none 10 none [seg 0 [0xaa, 0xbb], seg 2 [0xcc]] 3
  let dFin := rd .sizeKnown 3 (some 3) 10 none
    [seg 0 [0xaa, 0xbb], seg 2 [0xcc]] 3
  let dFinAt0 := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFinSize := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dReset := rd .reset 2 (some 2) 10 (some (vr 1 (by decide))) [] 2
  [ checkEq "consume/matching-in-order"
      (.ok (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.consumeFrame sid0 fresh
        (.stream (vr 0 (by decide)) (vr 0 (by decide)) false [0xaa, 0xbb]))
  , checkEq "consume/matching-offset" (.ok dOffset)
      (RecvData.consumeFrame sid0 fresh
        (.stream (vr 0 (by decide)) (vr 2 (by decide)) false [0xcc]))
  , checkEq "consume/matching-fin" (.ok dFinAt0)
      (RecvData.consumeFrame sid0 fresh
        (.stream (vr 0 (by decide)) (vr 0 (by decide)) true [0xaa, 0xbb]))
  , checkEq "consume/chained-offset-then-fill" (.ok dFilled)
      (match RecvData.consumeFrame sid0 fresh
          (.stream (vr 0 (by decide)) (vr 2 (by decide)) false [0xcc]) with
       | .ok d1 =>
           RecvData.consumeFrame sid0 d1
             (.stream (vr 0 (by decide)) (vr 0 (by decide)) false [0xaa, 0xbb])
       | .error e => .error e)
  , checkEq "consume/chained-fill-then-fin" (.ok dFin)
      (match RecvData.consumeFrame sid0 fresh
          (.stream (vr 0 (by decide)) (vr 2 (by decide)) false [0xcc]) with
       | .ok d1 =>
           match RecvData.consumeFrame sid0 d1
               (.stream (vr 0 (by decide)) (vr 0 (by decide)) false [0xaa, 0xbb]) with
           | .ok d2 =>
               RecvData.consumeFrame sid0 d2
                 (.stream (vr 0 (by decide)) (vr 3 (by decide)) true [])
           | .error e => .error e
       | .error e => .error e)
  -- Receive-side refusals propagate unchanged from `receiveData`.
  , checkEq "consume/receive-limit-refusal" (.error .flowControlExceeded)
      (RecvData.consumeFrame sid4 (RecvData.initial 2)
        (.stream (vr 4 (by decide)) (vr 0 (by decide)) false [0xaa, 0xbb, 0xcc]))
  , checkEq "consume/receive-final-size-refusal" (.error .finalSizeMismatch)
      (RecvData.consumeFrame sid4 dFinSize
        (.stream (vr 4 (by decide)) (vr 2 (by decide)) false [0xcc]))
  , checkEq "consume/terminal-reset-refusal" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 dReset
        (.stream (vr 0 (by decide)) (vr 0 (by decide)) false [0xaa]))
  -- Wrong stream ID refusals paired with the matching-stream controls above.
  , checkEq "consume/wrong-stream-id" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 fresh
        (.stream (vr 4 (by decide)) (vr 0 (by decide)) false [0xaa]))
  , checkEq "consume/wrong-stream-id-reverse" (.error .invalidTransition)
      (RecvData.consumeFrame sid4 fresh
        (.stream (vr 0 (by decide)) (vr 0 (by decide)) false [0xaa]))
  -- Non-STREAM frame refusals paired with the matching controls above.
  , checkEq "consume/non-stream-ping" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 fresh .ping)
  , checkEq "consume/non-stream-padding" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 fresh .padding)
  , checkEq "consume/non-stream-reset" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 fresh
        (.resetStream (vr 0 (by decide)) (vr 1 (by decide)) (vr 2 (by decide))))
  , checkEq "consume/non-stream-max-data" (.error .invalidTransition)
      (RecvData.consumeFrame sid0 fresh (.maxData (vr 5 (by decide))))
  -- Valid control: matching-stream FIN frame accepted in the same group as the refusals.
  , checkEq "control/matching-fin" (.ok dFinAt0)
      (RecvData.consumeFrame sid0 fresh
        (.stream (vr 0 (by decide)) (vr 0 (by decide)) true [0xaa, 0xbb]))
  ]

/-- Malformed STREAM wire bytes are refused by the existing frame codec while equivalent valid
wire bytes decode and consume through `RecvData.consumeFrame`, including wrong-stream and
non-STREAM frames decoded from valid wire bytes. -/
def wireCases : List CheckCase :=
  let dDecoded := rd .recv 2 none 10 none [seg 0 [0x11, 0x22]] 2
  let dDecodedOffFin := rd .sizeKnown 3 (some 3) 10 none [seg 2 [0x33]] 0
  [ checkEq "wire/malformed-truncated-stream-id" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a])
  , checkEq "wire/malformed-truncated-length-field" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a, 0x04])
  , checkEq "wire/malformed-overlong-payload" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x02, 0x11])
  , checkEq "wire/malformed-noncanonical-stream-id" (.decodedRefused .nonCanonical)
      (decodeThenConsume sid4 fresh [0x08, 0x40, 0x01])
  , checkEq "wire/malformed-truncated-offset" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0e, 0x04, 0x40])
  -- Valid decode-and-consume controls in the same group.
  , checkEq "wire/valid-decode-consume" (.consumed dDecoded [])
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x02, 0x11, 0x22])
  , checkEq "wire/valid-decode-consume-off-fin" (.consumed dDecodedOffFin [])
      (decodeThenConsume sid4 fresh [0x0f, 0x04, 0x02, 0x01, 0x33])
  , checkEq "wire/valid-decode-consume-trailing" (.consumed (rd .recv 1 none 10 none
        [seg 0 [0xaa]] 1) [0x01])
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x01, 0xaa, 0x01])
  , checkEq "wire/decoded-wrong-stream-refused" (.consumeRefused .invalidTransition)
      (decodeThenConsume sid4 fresh [0x0a, 0x00, 0x01, 0xaa])
  , checkEq "wire/decoded-non-stream-refused" (.consumeRefused .invalidTransition)
      (decodeThenConsume sid4 fresh [0x01])
  ]

def groups : List CheckGroup :=
  [ { name := "streamdata/reassembly", cases := reassemblyCases }
  , { name := "streamdata/final-size", cases := finalSizeCases }
  , { name := "streamdata/reset", cases := resetCases }
  , { name := "streamdata/to-varint", cases := toVarintCases }
  , { name := "streamdata/consume", cases := consumeCases }
  , { name := "streamdata/consume-wire", cases := wireCases }
  ]

end StreamData
end Vectors
end QuicCheck
