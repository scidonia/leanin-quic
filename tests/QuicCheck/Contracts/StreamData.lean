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

private def sid0 : StreamId := ⟨0, by decide⟩
private def sid4 : StreamId := ⟨4, by decide⟩

private def consumeFrames (sid : StreamId) (d : RecvData) :
    List Frame → Except StreamError RecvData
  | [] => .ok d
  | f :: rest =>
      match RecvData.consumeFrame sid d f with
      | .ok d' => consumeFrames sid d' rest
      | .error e => .error e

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

/-- Scenario 4: `StreamId.toVarint` value mapping and varint codec roundtrip.

`StreamId.toVarint` maps a bounded `StreamId` value to the exact `Varint` with the same numeric
value, including the canonical varint-width boundaries; the resulting `Varint` encodes to the
canonical QUIC varint wire bytes and decodes back to an equal value.
-/
def toVarintCases : List CheckCase :=
  [ checkEq "to-varint/zero" (v 0 (by decide))
      (StreamId.toVarint ⟨0, by decide⟩)
  , checkEq "to-varint/four" (v 4 (by decide)) (StreamId.toVarint sid4)
  , checkEq "to-varint/two-byte-min" (v 64 (by decide))
      (StreamId.toVarint ⟨64, by decide⟩)
  , checkEq "to-varint/two-byte-max" (v 16383 (by decide))
      (StreamId.toVarint ⟨16383, by decide⟩)
  , checkEq "to-varint/four-byte-min" (v 16384 (by decide))
      (StreamId.toVarint ⟨16384, by decide⟩)
  , checkEq "to-varint/eight-byte-min" (v 1073741824 (by decide))
      (StreamId.toVarint ⟨1073741824, by decide⟩)
  , checkEq "to-varint/max" (v (2 ^ 62 - 1) (by decide))
      (StreamId.toVarint ⟨2 ^ 62 - 1, by decide⟩)
  , checkEq "to-varint/encode-one-byte" [0x04]
      (Varint.encode (StreamId.toVarint sid4))
  , checkEq "to-varint/encode-two-byte" [0x40, 0x40]
      (Varint.encode (StreamId.toVarint ⟨64, by decide⟩))
  , checkEq "to-varint/roundtrip" (.ok (v 4 (by decide), []))
      (Varint.decode (Varint.encode (StreamId.toVarint sid4)))
  ]

/-- Scenario 5: `RecvData.consumeFrame` stream dispatch and refusals with valid controls.

`RecvData.consumeFrame sid d f` accepts exactly a `.stream fid offset fin data` frame whose
`fid.value = sid.value`, applying the frame's offset, FIN flag, and payload through
`RecvData.receiveData` and returning the full updated `RecvData`; a frame for another stream ID
or any non-STREAM frame refuses with `.invalidTransition`, and receive-side refusals propagate
unchanged, with valid matching-stream controls in the same group.
-/
def consumeCases : List CheckCase :=
  let dFinSize := rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2
  let dReset := rd .reset 2 (some 2) 10 (some (v 1 (by decide))) [] 2
  [ checkEq "consume/matching-in-order"
      (okData (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb]))
  , checkEq "consume/matching-offset"
      (okData (rd .recv 3 none 10 none [seg 2 [0xcc]] 0))
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 0 (by decide)) (v 2 (by decide)) false [0xcc]))
  , checkEq "consume/matching-fin"
      (okData (rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 0 (by decide)) (v 0 (by decide)) true [0xaa, 0xbb]))
  , checkEq "consume/matching-distinct-serial"
      (okData (rd .recv 3 none 10 none [seg 2 [0xcc]] 0))
      (RecvData.consumeFrame sid4 fresh
        (.stream (v 4 (by decide)) (v 2 (by decide)) false [0xcc]))
  , checkEq "consume/matching-off-fin"
      (okData (rd .sizeKnown 3 (some 3) 10 none [seg 2 [0x33]] 0))
      (RecvData.consumeFrame sid4 fresh
        (.stream (v 4 (by decide)) (v 2 (by decide)) true [0x33]))
  , checkEq "consume/chained-offset-then-fill"
      (okData (rd .recv 3 none 10 none
        [seg 0 [0xaa, 0xbb], seg 2 [0xcc]] 3))
      (consumeFrames sid0 fresh
        [ .stream (v 0 (by decide)) (v 2 (by decide)) false [0xcc]
        , .stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb] ])
  , checkEq "consume/chained-fill-then-fin"
      (okData (rd .sizeKnown 3 (some 3) 10 none
        [seg 0 [0xaa, 0xbb], seg 2 [0xcc]] 3))
      (consumeFrames sid0 fresh
        [ .stream (v 0 (by decide)) (v 2 (by decide)) false [0xcc]
        , .stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb]
        , .stream (v 0 (by decide)) (v 3 (by decide)) true [] ])
  , -- Receive-side refusals paired with accepted controls in the same run.
    checkEq "consume/receive-limit-refusal" (errData .flowControlExceeded)
      (RecvData.consumeFrame sid4 (RecvData.initial 2)
        (.stream (v 4 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb, 0xcc]))
  , checkEq "consume/receive-final-size-refusal" (errData .finalSizeMismatch)
      (RecvData.consumeFrame sid4 dFinSize
        (.stream (v 4 (by decide)) (v 2 (by decide)) false [0xcc]))
  , checkEq "consume/terminal-reset-refusal" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 dReset
        (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa]))
  , checkEq "consume/wrong-stream-id" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 4 (by decide)) (v 0 (by decide)) false [0xaa]))
  , checkEq "consume/wrong-stream-id-reverse" (errData .invalidTransition)
      (RecvData.consumeFrame sid4 fresh
        (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa]))
  , checkEq "consume/wrong-stream-id-exact-value" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 1 (by decide)) (v 0 (by decide)) false [0xaa]))
  , checkEq "consume/non-stream-ping" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh .ping)
  , checkEq "consume/non-stream-padding" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh .padding)
  , checkEq "consume/non-stream-reset" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh
        (.resetStream (v 0 (by decide)) (v 1 (by decide)) (v 2 (by decide))))
  , checkEq "consume/non-stream-max-data" (errData .invalidTransition)
      (RecvData.consumeFrame sid0 fresh (.maxData (v 5 (by decide))))
  , -- Valid controls in the same run.
    checkEq "control/matching-fin"
      (okData (rd .sizeKnown 2 (some 2) 10 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.consumeFrame sid0 fresh
        (.stream (v 0 (by decide)) (v 0 (by decide)) true [0xaa, 0xbb]))
  , checkEq "control/terminal-reset-state" (okData dReset)
      (RecvData.receiveReset
        (rd .recv 2 none 10 none [seg 0 [0xaa, 0xbb]] 2) (v 1 (by decide)) 2)
  , checkEq "control/final-size-accepted" (okData dFinSize)
      (RecvData.consumeFrame sid4 dFinSize
        (.stream (v 4 (by decide)) (v 2 (by decide)) false []))
  , checkEq "control/limit-exact-accepted"
      (okData (rd .recv 2 none 2 none [seg 0 [0xaa, 0xbb]] 2))
      (RecvData.consumeFrame sid4 (RecvData.initial 2)
        (.stream (v 4 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb]))
  ]

/-- Scenario 6: STREAM wire decode followed by receive-path consumption.

Malformed STREAM wire bytes are refused by `Frame.decodeFrame` with the typed `CodecError` and
never reach `RecvData.consumeFrame`; valid wire bytes decode to the exact `.stream` frame and
consume at the matching `StreamId`, preserving any trailing suffix, while decoded wrong-stream
or non-STREAM frames are refused with `.invalidTransition`, with valid decode-and-consume
controls in the same group.
-/
def wireCases : List CheckCase :=
  let dDecoded := rd .recv 2 none 10 none [seg 0 [0x11, 0x22]] 2
  let dDecodedOffFin := rd .sizeKnown 3 (some 3) 10 none [seg 2 [0x33]] 0
  [ checkEq "wire/decode-len-frame"
      (.ok (.stream (v 4 (by decide)) (v 0 (by decide)) false [0x11, 0x22], []))
      (decodeFrame [0x0a, 0x04, 0x02, 0x11, 0x22])
  , checkEq "wire/decode-off-fin-frame"
      (.ok (.stream (v 4 (by decide)) (v 2 (by decide)) true [0x33], []))
      (decodeFrame [0x0f, 0x04, 0x02, 0x01, 0x33])
  , checkEq "wire/malformed-truncated-stream-id" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a])
  , checkEq "wire/malformed-truncated-length-field" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a, 0x04])
  , checkEq "wire/malformed-overlong-payload" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x02, 0x11])
  , checkEq "wire/malformed-noncanonical-stream-id" (.decodedRefused .nonCanonical)
      (decodeThenConsume sid4 fresh [0x08, 0x40, 0x01])
  , checkEq "wire/malformed-truncated-offset" (.decodedRefused .truncated)
      (decodeThenConsume sid4 fresh [0x0e, 0x04, 0x40])
  , checkEq "wire/valid-decode-consume" (.consumed dDecoded [])
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x02, 0x11, 0x22])
  , checkEq "wire/valid-decode-consume-off-fin" (.consumed dDecodedOffFin [])
      (decodeThenConsume sid4 fresh [0x0f, 0x04, 0x02, 0x01, 0x33])
  , checkEq "wire/valid-decode-consume-trailing"
      (.consumed (rd .recv 1 none 10 none [seg 0 [0xaa]] 1) [0x01])
      (decodeThenConsume sid4 fresh [0x0a, 0x04, 0x01, 0xaa, 0x01])
  , checkEq "wire/decoded-wrong-stream-refused" (.consumeRefused .invalidTransition)
      (decodeThenConsume sid4 fresh [0x0a, 0x00, 0x01, 0xaa])
  , checkEq "wire/decoded-non-stream-refused" (.consumeRefused .invalidTransition)
      (decodeThenConsume sid4 fresh [0x01])
  ]

private def sender (state : SendState) (nextOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) : SendStream :=
  { state, nextOffset, finalSize, maxData, resetCode }

private def produceTwo (s : SendStream) (sid : StreamId) (data1 : Bytes) (fin1 : Bool)
    (data2 : Bytes) (fin2 : Bool) : Except StreamError (Frame × Frame × SendStream) :=
  match SendStream.produceStreamFrame s sid data1 fin1 with
  | .error e => .error e
  | .ok (f1, s1) =>
      match SendStream.produceStreamFrame s1 sid data2 fin2 with
      | .error e => .error e
      | .ok (f2, s2) => .ok (f1, f2, s2)

private def refuseThenProduce (s : SendStream) (sid : StreamId) (data1 : Bytes) (fin1 : Bool)
    (data2 : Bytes) (fin2 : Bool) : Option (StreamError × Frame × SendStream) :=
  match SendStream.produceStreamFrame s sid data1 fin1 with
  | .ok _ => none
  | .error e =>
      match SendStream.produceStreamFrame s sid data2 fin2 with
      | .ok (f, s') => some (e, f, s')
      | .error _ => none

private def produceThenEncode (s : SendStream) (sid : StreamId) (data : Bytes) (fin : Bool) :
    Except StreamError (Except CodecError Bytes × SendStream) :=
  match SendStream.produceStreamFrame s sid data fin with
  | .error e => .error e
  | .ok (f, s') => .ok (encodeFrame f, s')

private def produceThenEncodeDecode (s : SendStream) (sid : StreamId) (data : Bytes)
    (fin : Bool) : Except StreamError (Except CodecError (Frame × Bytes) × SendStream) :=
  match SendStream.produceStreamFrame s sid data fin with
  | .error e => .error e
  | .ok (f, s') =>
      match encodeFrame f with
      | .error e => .ok (.error e, s')
      | .ok bs =>
          match decodeFrame bs with
          | .error e => .ok (.error e, s')
          | .ok parsed => .ok (.ok parsed, s')

/-- Scenario 7: STREAM frame production from a send stream.

`SendStream.produceStreamFrame` returns a `.stream` frame carrying the sender's stream ID,
pre-send offset, payload and FIN flag while advancing the sender through `SendStream.send`; FIN
enters `.sent` with `finalSize := some nextOffset`, non-FIN stays open in `.send` and preserves
any existing final size, and zero-length, exact-limit, chained and near-bound productions bind
the full frame and sender structures.
-/
def produceCases : List CheckCase :=
  let readyZero := sender .ready 0 none 10 none
  let openSender := sender .send 5 none 10 none
  [ checkEq "produce/ready-data"
      (.ok (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb],
        sender .send 2 none 10 none))
      (SendStream.produceStreamFrame readyZero sid0 [0xaa, 0xbb] false)
  , checkEq "produce/send-offset-data"
      (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) false [0xcc],
        sender .send 6 none 10 none))
      (SendStream.produceStreamFrame openSender sid4 [0xcc] false)
  , checkEq "produce/send-offset-fin"
      (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) true [0xaa, 0xbb],
        sender .sent 7 (some 7) 10 none))
      (SendStream.produceStreamFrame openSender sid4 [0xaa, 0xbb] true)
  , checkEq "produce/zero-length-fin"
      (.ok (.stream (v 0 (by decide)) (v 0 (by decide)) true [],
        sender .sent 0 (some 0) 10 none))
      (SendStream.produceStreamFrame readyZero sid0 [] true)
  , checkEq "produce/zero-length-open"
      (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) false [],
        sender .send 5 none 10 none))
      (SendStream.produceStreamFrame openSender sid4 [] false)
  , checkEq "produce/exact-limit"
      (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) false
        [0x01, 0x02, 0x03, 0x04, 0x05], sender .send 10 none 10 none))
      (SendStream.produceStreamFrame openSender sid4 [0x01, 0x02, 0x03, 0x04, 0x05] false)
  , checkEq "produce/exact-limit-fin"
      (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) true
        [0x01, 0x02, 0x03, 0x04, 0x05], sender .sent 10 (some 10) 10 none))
      (SendStream.produceStreamFrame openSender sid4 [0x01, 0x02, 0x03, 0x04, 0x05] true)
  , checkEq "produce/no-fin-preserves-final-size"
      (.ok (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb, 0xcc],
        sender .send 3 (some 3) 10 none))
      (SendStream.produceStreamFrame (sender .ready 0 (some 3) 10 none) sid0
        [0xaa, 0xbb, 0xcc] false)
  , checkEq "produce/chained-open-then-fin"
      (.ok (.stream (v 0 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb, 0xcc],
        .stream (v 0 (by decide)) (v 3 (by decide)) true [0xdd, 0xee],
        sender .sent 5 (some 5) 10 none))
      (produceTwo readyZero sid0 [0xaa, 0xbb, 0xcc] false [0xdd, 0xee] true)
  , checkEq "produce/near-bound-advance"
      (.ok (.stream (v 4 (by decide)) (v (2 ^ 62 - 2) (by decide)) false [0x01, 0x02],
        sender .send (2 ^ 62) none (2 ^ 62) none))
      (SendStream.produceStreamFrame (sender .send (2 ^ 62 - 2) none (2 ^ 62) none) sid4
        [0x01, 0x02] false)
  ]

/-- Scenario 8: STREAM frame production refusals with valid controls.

Production refuses over-limit payloads with `.flowControlExceeded`, terminal sender states
(`.sent`, `.reset`, `.data`) with `.invalidTransition`, and a sender offset at or above `2^62`
with `.offsetOutOfRange` before any send transition; valid controls in the same group produce
from the same sender forms, show a refused sender remains unchanged and usable, and show
immediately below-bound production accepted.
-/
def produceRefusalCases : List CheckCase :=
  let openSender := sender .send 5 none 10 none
  let sent := sender .sent 5 (some 5) 10 none
  let rst := sender .reset 5 (some 5) 10 (some (v 1 (by decide)))
  let dataRecvd := sender .data 5 (some 5) 10 none
  let boundSender := sender .send (2 ^ 62) none (2 ^ 62 + 5) none
  let belowBound := sender .send (2 ^ 62 - 1) none (2 ^ 62 - 1) none
  [ checkEq "produce/over-limit" (.error .flowControlExceeded)
      (SendStream.produceStreamFrame openSender sid0
        [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff] false)
  , checkEq "produce/over-limit-fin" (.error .flowControlExceeded)
      (SendStream.produceStreamFrame openSender sid0
        [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff] true)
  , checkEq "produce/over-limit-ready" (.error .flowControlExceeded)
      (SendStream.produceStreamFrame (sender .ready 0 none 2 none) sid4
        [0xaa, 0xbb, 0xcc] false)
  , checkEq "produce/after-fin" (.error .invalidTransition)
      (SendStream.produceStreamFrame sent sid0 [0xaa] false)
  , checkEq "produce/after-fin-zero-length" (.error .invalidTransition)
      (SendStream.produceStreamFrame sent sid0 [] true)
  , checkEq "produce/after-reset" (.error .invalidTransition)
      (SendStream.produceStreamFrame rst sid0 [0xaa] false)
  , checkEq "produce/after-data-recv" (.error .invalidTransition)
      (SendStream.produceStreamFrame dataRecvd sid4 [0xaa] false)
  , checkEq "produce/offset-bound-exact" (.error .offsetOutOfRange)
      (SendStream.produceStreamFrame (sender .send (2 ^ 62) none (2 ^ 62) none) sid0 [] false)
  , checkEq "produce/offset-bound-data" (.error .offsetOutOfRange)
      (SendStream.produceStreamFrame boundSender sid4 [0xaa] false)
  , checkEq "produce/offset-bound-fin" (.error .offsetOutOfRange)
      (SendStream.produceStreamFrame boundSender sid0 [0xaa] true)
  , checkEq "produce/offset-bound-above" (.error .offsetOutOfRange)
      (SendStream.produceStreamFrame (sender .send (2 ^ 62 + 1) none (2 ^ 62 + 5) none) sid0
        [] false)
  , checkEq "produce/offset-bound-terminal-precedence" (.error .offsetOutOfRange)
      (SendStream.produceStreamFrame
        (sender .sent (2 ^ 62) (some (2 ^ 62)) (2 ^ 62) none) sid0 [] false)
  , -- Valid controls paired with the refusals in the same group.
    checkEq "control/open-accepted"
      (.ok (.stream (v 0 (by decide)) (v 5 (by decide)) false [0xaa],
        sender .send 6 none 10 none))
      (SendStream.produceStreamFrame openSender sid0 [0xaa] false)
  , checkEq "control/refused-sender-still-accepts"
      (some (.flowControlExceeded,
        .stream (v 0 (by decide)) (v 5 (by decide)) false [0xaa],
        sender .send 6 none 10 none))
      (refuseThenProduce openSender sid0 [0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff] false
        [0xaa] false)
  , checkEq "control/offset-below-bound"
      (.ok (.stream (v 0 (by decide)) (v (2 ^ 62 - 1) (by decide)) false [],
        sender .send (2 ^ 62 - 1) none (2 ^ 62 - 1) none))
      (SendStream.produceStreamFrame belowBound sid0 [] false)
  , checkEq "control/exact-limit-ready"
      (.ok (.stream (v 4 (by decide)) (v 0 (by decide)) false [0xaa, 0xbb],
        sender .send 2 none 2 none))
      (SendStream.produceStreamFrame (sender .ready 0 none 2 none) sid4 [0xaa, 0xbb] false)
  ]

/-- Scenario 9: produced STREAM frames encode to canonical wire bytes and decode back.

A frame produced by `SendStream.produceStreamFrame` encodes through `Frame.encodeFrame` to the
exact canonical QUIC STREAM wire bytes (LEN always set, OFF and Offset present exactly when the
offset is non-zero, FIN bit set for FIN) and decodes through `Frame.decodeFrame` back to the
exact produced frame with an empty suffix, with the updated `SendStream` bound alongside.
-/
def produceWireCases : List CheckCase :=
  let readyZero := sender .ready 0 none 10 none
  let openSender := sender .send 5 none 10 none
  [ checkEq "produce-wire/encode-off-fin"
      (.ok (.ok [0x0f, 0x04, 0x05, 0x02, 0xaa, 0xbb],
        sender .sent 7 (some 7) 10 none))
      (produceThenEncode openSender sid4 [0xaa, 0xbb] true)
  , checkEq "produce-wire/decode-roundtrip-off-fin"
      (.ok (.ok (.stream (v 4 (by decide)) (v 5 (by decide)) true [0xaa, 0xbb], []),
        sender .sent 7 (some 7) 10 none))
      (produceThenEncodeDecode openSender sid4 [0xaa, 0xbb] true)
  , checkEq "produce-wire/encode-off-zero"
      (.ok (.ok [0x0a, 0x00, 0x02, 0xaa, 0xbb], sender .send 2 none 10 none))
      (produceThenEncode readyZero sid0 [0xaa, 0xbb] false)
  , checkEq "produce-wire/encode-off-zero-fin"
      (.ok (.ok [0x0b, 0x04, 0x02, 0x11, 0x22], sender .sent 2 (some 2) 10 none))
      (produceThenEncode readyZero sid4 [0x11, 0x22] true)
  , checkEq "produce-wire/encode-zero-length-fin"
      (.ok (.ok [0x0b, 0x00, 0x00], sender .sent 0 (some 0) 10 none))
      (produceThenEncode readyZero sid0 [] true)
  , checkEq "produce-wire/decode-roundtrip-zero-fin"
      (.ok (.ok (.stream (v 0 (by decide)) (v 0 (by decide)) true [], []),
        sender .sent 0 (some 0) 10 none))
      (produceThenEncodeDecode readyZero sid0 [] true)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/streamdata/reassembly", cases := reassemblyCases }
  , { name := "contract/streamdata/final-size", cases := finalSizeCases }
  , { name := "contract/streamdata/reset", cases := resetCases }
  , { name := "contract/streamdata/to-varint", cases := toVarintCases }
  , { name := "contract/streamdata/consume", cases := consumeCases }
  , { name := "contract/streamdata/consume-wire", cases := wireCases }
  , { name := "contract/streamdata/produce", cases := produceCases }
  , { name := "contract/streamdata/produce-refusal", cases := produceRefusalCases }
  , { name := "contract/streamdata/produce-wire", cases := produceWireCases }
  ]

end StreamData
end Contracts
end QuicCheck
