import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Stream.Data`

Public-API contract scenarios for receive-side stream reassembly and final-size consistency
(RFC 9000 §2.2, §4):
(1) out-of-order and overlapping/duplicate payload ranges are stored as non-decreasing-offset
segments, `contiguous` advances only as gaps fill and stays within `highestOffset`, zero length
adds no segment, and over-limit reception refuses with `.flowControlExceeded`, with valid
controls in the same run;
(2) FIN fixes `finalSize` and enters `.sizeKnown` while preserving segments and `contiguous`,
data within a known final size remains accepted, and data/FIN beyond a known final size,
conflicting FINs, FIN below the highest offset, and receive-limit overruns refuse with
`.finalSizeMismatch` or `.flowControlExceeded`, with valid controls;
(3) RESET_STREAM consistent with buffered data, the receive limit, and any recorded FIN enters
terminal `.reset` with the supplied code and final size, clears segments, and preserves
`contiguous`; inconsistent or over-limit resets refuse and later data or reset on the terminal
state refuses with `.invalidTransition`, with valid open-stream controls.
-/

namespace QuicCheck
namespace Contracts
namespace StreamData

open Quic
open QuicCheck

private def rd (state : RecvState) (highestOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) (segments : List Segment)
    (contiguous : Nat) : RecvData :=
  { stream := { state, highestOffset, finalSize, maxData, resetCode }
    segments := segments
    contiguous := contiguous }

private def seg (offset : Nat) (data : Bytes) : Segment :=
  { offset := offset, data := data }

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint := ⟨n, hn⟩

private def okData (d : RecvData) : Except StreamError RecvData := .ok d

private def errData (e : StreamError) : Except StreamError RecvData := .error e

private def receiveThreeGapFill (d : RecvData) : Except StreamError RecvData :=
  match RecvData.receiveData d 0 [0xaa] false with
  | .ok d1 =>
      match RecvData.receiveData d1 1 [0xbb, 0xcc, 0xdd] false with
      | .ok d2 => RecvData.receiveData d2 4 [0xee] false
      | .error e => .error e
  | .error e => .error e

private def resetThenData (d : RecvData) (code : Varint) (finalSize : Nat)
    (offset : Nat) (data : Bytes) (fin : Bool) : Except StreamError RecvData :=
  match RecvData.receiveReset d code finalSize with
  | .ok d1 => RecvData.receiveData d1 offset data fin
  | .error e => .error e

private def resetThenReset (d : RecvData) (code1 : Varint) (finalSize1 : Nat)
    (code2 : Varint) (finalSize2 : Nat) : Except StreamError RecvData :=
  match RecvData.receiveReset d code1 finalSize1 with
  | .ok d1 => RecvData.receiveReset d1 code2 finalSize2
  | .error e => .error e

private def fresh : RecvData := RecvData.initial 10

/-- Scenario 1: receive reassembly of out-of-order, overlapping and duplicate ranges.

Out-of-order and overlapping/duplicate payload ranges are stored as non-decreasing-offset
segments, `contiguous` equals the largest gap-free prefix from offset zero and advances only as
gaps fill, zero length adds no segment, and over-limit reception refuses with
`.flowControlExceeded`, with valid controls in the same run.
-/
def reassemblyCases : List CheckCase :=
  let dOut := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dPrefix := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dGap1 := rd .recv 6 none 10 none [seg 0 [0xaa], seg 5 [0xcc]] 1
  let dGap4 := rd .recv 6 none 10 none
    [seg 0 [0xaa], seg 1 [0xbb, 0xcc, 0xdd], seg 5 [0xcc]] 4
  let dGap6 := rd .recv 6 none 10 none
    [seg 0 [0xaa], seg 1 [0xbb, 0xcc, 0xdd], seg 4 [0xee], seg 5 [0xcc]] 6
  [ checkEq "initial-empty" (okData (rd .recv 0 none 10 none [] 0))
      (.ok (RecvData.initial 10))
  , checkEq "in-order-contiguous" (okData (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] false)
  , checkEq "out-of-order-gap" (okData dOut)
      (RecvData.receiveData fresh 5 [0xcc] false)
  , checkEq "gap-fill-1" (okData dGap1)
      (RecvData.receiveData dOut 0 [0xaa] false)
  , checkEq "gap-fill-4" (okData dGap4)
      (RecvData.receiveData dGap1 1 [0xbb, 0xcc, 0xdd] false)
  , checkEq "gap-fill-6" (okData dGap6)
      (RecvData.receiveData dGap4 4 [0xee] false)
  , checkEq "gap-fill-sequence" (okData dGap6)
      (receiveThreeGapFill dOut)
  , checkEq "overlap-lower-preserves" (okData (rd .recv 2 none 10 none
        [seg 0 [0xaa, 0xbb], seg 1 [0xbb]] 2))
      (RecvData.receiveData (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2) 1 [0xbb] false)
  , checkEq "overlap-extends" (okData (rd .recv 3 none 10 none
        [seg 0 [0xaa, 0xbb], seg 1 [0xbb, 0xcc]] 3))
      (RecvData.receiveData dPrefix 1 [0xbb, 0xcc] false)
  , checkEq "duplicate-retained" (okData (rd .recv 2 none 10 none
        [seg 0 [0xaa, 0xbb], seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dPrefix 0 [0xaa, 0xbb] false)
  , checkEq "zero-length-no-segment" (okData dPrefix)
      (RecvData.receiveData dPrefix 2 [] false)
  , -- Refusals paired with valid controls in the same run.
    checkEq "refusal/data-over-limit" (errData .flowControlExceeded)
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb, 0xcc] false)
  , checkEq "refusal/out-of-order-over-limit" (errData .flowControlExceeded)
      (RecvData.receiveData (RecvData.initial 4) 3 [0xcc, 0xdd] false)
  , checkEq "refusal/zero-length-past-limit" (errData .flowControlExceeded)
      (RecvData.receiveData (RecvData.initial 2) 3 [] false)
  , checkEq "control/exact-limit" (okData (rd .recv 2 none 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb] false)
  , checkEq "control/zero-length-fresh" (okData (rd .recv 0 none 10 none [] 0))
      (RecvData.receiveData fresh 0 [] false)
  , checkEq "control/zero-length-at-limit" (okData (rd .recv 2 none 2 none [] 0))
      (RecvData.receiveData (RecvData.initial 2) 2 [] false)
  ]

/-- Scenario 2: FIN final-size consistency and refusals with valid controls.

FIN fixes `finalSize` at the end offset and enters `.sizeKnown` while preserving segments and
`contiguous`; data within a known final size remains accepted; data/FIN beyond a known final
size, conflicting FINs, FIN below the highest offset, and receive-limit overruns refuse with
`.finalSizeMismatch` or `.flowControlExceeded`, with valid controls in the same run.
-/
def finalSizeCases : List CheckCase :=
  let dInOrder := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFin2 := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFin5 := rd .sizeKnown 5 (some 5) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dOut := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dFinAfterGap := rd .sizeKnown 6 (some 6) 10 none
    [seg 2 [0xaa, 0xbb, 0xcc, 0xdd], seg 5 [0xcc]] 0
  [ checkEq "fin/fixes-final-size" (okData dFin2)
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] true)
  , checkEq "fin/at-existing-prefix" (okData dFin2)
      (RecvData.receiveData dInOrder 2 [] true)
  , checkEq "fin/ahead-of-buffered-data" (okData dFin5)
      (RecvData.receiveData dInOrder 5 [] true)
  , checkEq "fin/after-gap" (okData dFinAfterGap)
      (RecvData.receiveData dOut 2 [0xaa, 0xbb, 0xcc, 0xdd] true)
  , checkEq "size-known/data-within-final"
      (okData (rd .sizeKnown 2 (some 2) 10 none
        [seg 0 [0xaa], seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dFin2 0 [0xaa] false)
  , checkEq "size-known/zero-length-at-final" (okData dFin2)
      (RecvData.receiveData dFin2 2 [] false)
  , checkEq "size-known/matching-fin" (okData dFin2)
      (RecvData.receiveData dFin2 2 [] true)
  , -- Refusals paired with valid controls in the same run.
    checkEq "refusal/data-beyond-final" (errData .finalSizeMismatch)
      (RecvData.receiveData dFin2 2 [0xcc] false)
  , checkEq "refusal/fin-beyond-final" (errData .finalSizeMismatch)
      (RecvData.receiveData dFin2 2 [0xcc] true)
  , checkEq "refusal/conflicting-fin-smaller" (errData .finalSizeMismatch)
      (RecvData.receiveData dFin5 0 [0xaa, 0xbb] true)
  , checkEq "refusal/fin-below-highest" (errData .finalSizeMismatch)
      (RecvData.receiveData dOut 2 [0xaa] true)
  , checkEq "refusal/data-over-limit" (errData .flowControlExceeded)
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb, 0xcc] false)
  , checkEq "refusal/fin-over-limit" (errData .flowControlExceeded)
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb, 0xcc] true)
  , checkEq "control/exact-limit-data" (okData (rd .recv 2 none 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb] false)
  , checkEq "control/exact-limit-fin"
      (okData (rd .sizeKnown 2 (some 2) 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData (RecvData.initial 2) 0 [0xaa, 0xbb] true)
  , checkEq "control/fin-at-highest" (okData dFinAfterGap)
      (RecvData.receiveData dOut 2 [0xaa, 0xbb, 0xcc, 0xdd] true)
  , checkEq "control/data-within-final"
      (okData (rd .sizeKnown 2 (some 2) 10 none
        [seg 0 [0xaa], seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData dFin2 0 [0xaa] false)
  , checkEq "control/fin-exact-known-size" (okData dFin2)
      (RecvData.receiveData dFin2 2 [] true)
  ]

/-- Scenario 3: RESET_STREAM reception, terminal refusal and valid controls.

RESET_STREAM consistent with buffered data, the receive limit and any recorded FIN enters
terminal `.reset` with the supplied code and final size, clears segments and preserves
`contiguous`; conflicting or over-limit resets refuse, and later data or reset on the terminal
state refuses with `.invalidTransition`, with valid open-stream controls in the same run.
-/
def resetCases : List CheckCase :=
  let code1 := v 1 (by decide)
  let code2 := v 2 (by decide)
  let dInOrder := rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2
  let dFin2 := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dOut := rd .recv 6 none 10 none [seg 5 [0xcc]] 0
  let dRst := rd .reset 2 (some 5) 10 (some code1) [] 2
  let dFreshRst := rd .reset 0 (some 0) 10 (some code1) [] 0
  [ checkEq "reset/from-buffered-data"
      (okData (rd .reset 2 (some 5) 10 (some code1) [] 2))
      (RecvData.receiveReset dInOrder code1 5)
  , checkEq "reset/agrees-with-fin"
      (okData (rd .reset 2 (some 2) 10 (some code2) [] 2))
      (RecvData.receiveReset dFin2 code2 2)
  , checkEq "reset/fresh-zero" (okData dFreshRst)
      (RecvData.receiveReset fresh code1 0)
  , checkEq "reset/out-of-order-clears-segments"
      (okData (rd .reset 6 (some 6) 10 (some code1) [] 0))
      (RecvData.receiveReset dOut code1 6)
  , checkEq "reset/exact-limit"
      (okData (rd .reset 0 (some 2) 2 (some code2) [] 0))
      (RecvData.receiveReset (RecvData.initial 2) code2 2)
  , checkEq "reset/distinct-code"
      (okData (rd .reset 0 (some 3) 10 (some code2) [] 0))
      (RecvData.receiveReset fresh code2 3)
  , -- Refusals paired with accepted reset cases in the same run.
    checkEq "refusal/conflicting-fin" (errData .finalSizeMismatch)
      (RecvData.receiveReset dFin2 code1 3)
  , checkEq "refusal/below-highest" (errData .finalSizeMismatch)
      (RecvData.receiveReset dOut code1 5)
  , checkEq "refusal/exceeds-limit" (errData .flowControlExceeded)
      (RecvData.receiveReset (RecvData.initial 2) code1 3)
  , -- Terminal reset refusals, direct and chained.
    checkEq "terminal/data" (errData .invalidTransition)
      (RecvData.receiveData dRst 0 [0xaa] false)
  , checkEq "terminal/fin" (errData .invalidTransition)
      (RecvData.receiveData dRst 2 [] true)
  , checkEq "terminal/zero-length" (errData .invalidTransition)
      (RecvData.receiveData dRst 0 [] false)
  , checkEq "terminal/reset" (errData .invalidTransition)
      (RecvData.receiveReset dRst code2 5)
  , checkEq "terminal/chained-data" (errData .invalidTransition)
      (resetThenData fresh code1 0 0 [0xaa] false)
  , checkEq "terminal/chained-reset" (errData .invalidTransition)
      (resetThenReset fresh code1 0 code2 0)
  , -- Valid open-stream controls.
    checkEq "control/open-data-still-accepted"
      (okData (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.receiveData fresh 0 [0xaa, 0xbb] false)
  , checkEq "control/open-reset-still-accepted" (okData dFreshRst)
      (RecvData.receiveReset fresh code1 0)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/streamdata/reassembly", cases := reassemblyCases }
  , { name := "contract/streamdata/final-size", cases := finalSizeCases }
  , { name := "contract/streamdata/reset", cases := resetCases }
  ]

end StreamData
end Contracts
end QuicCheck
