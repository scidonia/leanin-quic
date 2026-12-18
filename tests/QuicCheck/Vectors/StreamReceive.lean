import Quic
import QuicCheck.Check

/-!
# Receiving stream check vectors

Check vectors for the RFC 9000 §3.2 receiving states: in-order and overlapping data offsets,
FIN final-size bookkeeping, final-size mismatch refusals, data beyond the known final size,
per-stream receive-limit refusal without state change, reset final-size agreement and conflicts,
terminal reset behavior (refusal of later data or reset), and valid controls in the same runs.
-/

namespace QuicCheck
namespace Vectors
namespace StreamReceive

open Quic
open QuicCheck

private def stream (state : RecvState) (highestOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) : RecvStream :=
  { state, highestOffset, finalSize, maxData, resetCode }

private def vr (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def fresh : RecvStream := stream .recv 0 none 10 none

/-- Data reception advances the highest offset monotonically from `.recv`, stays in `.recv`
until FIN, and accepts overlapping retransmissions within the receive limit. -/
def transitionCases : List CheckCase :=
  [ checkEq "recv/in-order-5" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  , checkEq "recv/contiguous-next-3" (.ok (stream .recv 8 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 3 false)
  , checkEq "recv/out-of-order-high" (.ok (stream .recv 8 none 10 none))
      (RecvStream.receiveData fresh 5 3 false)
  , checkEq "recv/overlap-lower-preserves" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 1 2 false)
  , checkEq "recv/overlap-extends" (.ok (stream .recv 7 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 3 4 false)
  , checkEq "recv/zero-length" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 0 false)
  , checkEq "size-known/data-within-final" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 0 5 false)
  , checkEq "size-known/overlap-preserves" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 2 3 false)
  , checkEq "data-recvd/duplicate-accepted" (.ok (stream .data 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .data 8 (some 8) 10 none) 0 8 false)
  -- Valid controls: zero-length at zero limit and exact-limit data accepted.
  , checkEq "control/zero-limit-zero-length" (.ok (stream .recv 0 none 0 none))
      (RecvStream.receiveData (stream .recv 0 none 0 none) 0 0 false)
  , checkEq "control/exact-limit" (.ok (stream .recv 10 none 10 none))
      (RecvStream.receiveData fresh 0 10 false)
  ]

/-- FIN fixes the final size and enters Size Known; later data within that final size is
accepted, while conflicting FIN sizes and data beyond the final size are refused. -/
def finalSizeCases : List CheckCase :=
  [ checkEq "fin/state-size-known" (.ok (stream .sizeKnown 5 (some 5) 10 none))
      (RecvStream.receiveData fresh 0 5 true)
  , checkEq "fin/zero-length-state" (.ok (stream .sizeKnown 5 (some 5) 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 0 true)
  , checkEq "fin/after-data" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 3 true)
  , checkEq "fin/matching-existing-final-size" (.ok (stream .sizeKnown 10 (some 10) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 5 (some 10) 10 none) 5 5 true)
  , checkEq "no-fin/preserves-final-size" (.ok (stream .sizeKnown 7 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 5 (some 8) 10 none) 5 2 false)
  , checkEq "no-fin/no-final-preserves-none" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  -- Final-size mismatches: FIN at a different size, FIN below received data, data past size.
  , checkEq "mismatch/fin-different-size" (.error .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 5 (some 10) 10 none) 5 2 true)
  , checkEq "mismatch/fin-below-existing-size" (.error .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 0 (some 10) 10 none) 0 5 true)
  , checkEq "mismatch/fin-below-highest-offset" (.error .finalSizeMismatch)
      (RecvStream.receiveData (stream .recv 8 none 10 none) 0 5 true)
  , checkEq "mismatch/data-beyond-final-size" (.error .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 3 (some 5) 10 none) 4 2 false)
  , checkEq "mismatch/data-beyond-final-size-fin" (.error .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 3 (some 5) 10 none) 5 1 true)
  -- Valid controls: data reaching the known final size is accepted.
  , checkEq "control/data-reaches-final-size" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 3 (some 8) 10 none) 3 5 false)
  , checkEq "control/fin-at-exact-final-size" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 3 (some 8) 10 none) 3 5 true)
  ]

/-- Receiving data or FIN whose new highest offset exceeds `maxData` is refused, and the
untouched state still accepts data within the limit. -/
def limitCases : List CheckCase :=
  [ checkEq "overrun/recv" (.error .flowControlExceeded)
      (RecvStream.receiveData fresh 0 11 false)
  , checkEq "overrun/offset-plus-len" (.error .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 6 false)
  , checkEq "overrun/fin" (.error .flowControlExceeded)
      (RecvStream.receiveData fresh 0 11 true)
  , checkEq "overrun/zero-limit" (.error .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 0 none 0 none) 0 1 false)
  , checkEq "overrun/existing-highest-above-limit" (.error .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 11 none 10 none) 0 1 false)
  , checkEq "control/exact-limit-fin" (.ok (stream .sizeKnown 10 (some 10) 10 none))
      (RecvStream.receiveData fresh 0 10 true)
  , checkEq "control/refused-state-still-accepts" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  , checkEq "control/overlap-within-limit" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 2 3 false)
  ]

/-- RESET_STREAM fixes a final size consistent with received data, the receive limit and any
FIN already recorded, records the error code, and enters terminal reset. -/
def resetCases : List CheckCase :=
  let code1 := vr 1 (by decide)
  let code2 := vr 2 (by decide)
  [ checkEq "reset/recv" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (RecvStream.receiveReset fresh code1 0)
  , checkEq "reset/with-received-data" (.ok (stream .reset 5 (some 5) 10 (some code1)))
      (RecvStream.receiveReset (stream .recv 5 none 10 none) code1 5)
  , checkEq "reset/final-size-above-highest" (.ok (stream .reset 5 (some 10) 10 (some code1)))
      (RecvStream.receiveReset (stream .recv 5 none 10 none) code1 10)
  , checkEq "reset/matching-fin-final-size" (.ok (stream .reset 5 (some 8) 10 (some code2)))
      (RecvStream.receiveReset (stream .sizeKnown 5 (some 8) 10 none) code2 8)
  , checkEq "reset/conflicting-fin-final-size" (.error .finalSizeMismatch)
      (RecvStream.receiveReset (stream .sizeKnown 5 (some 8) 10 none) code1 9)
  , checkEq "reset/final-size-below-highest" (.error .finalSizeMismatch)
      (RecvStream.receiveReset (stream .recv 8 none 10 none) code1 5)
  , checkEq "reset/final-size-exceeds-limit" (.error .flowControlExceeded)
      (RecvStream.receiveReset fresh code1 11)
  , checkEq "reset/zero-final-size-zero-data" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (RecvStream.receiveReset fresh code1 0)
  -- Valid control: a distinct code is recorded and maxData/highestOffset are preserved.
  , checkEq "control/distinct-code" (.ok (stream .reset 0 (some 3) 10 (some code2)))
      (RecvStream.receiveReset fresh code2 3)
  ]

/-- Once reset (or in terminal Data Read) no further data or reset is accepted, with valid
controls for open states in the same run. -/
def terminalRefusalCases : List CheckCase :=
  let code1 := vr 1 (by decide)
  let code2 := vr 2 (by decide)
  let rst := stream .reset 5 (some 5) 10 (some code1)
  let read := stream .dataRecvd 5 (some 5) 10 none
  [ checkEq "after-reset/data" (.error .invalidTransition)
      (RecvStream.receiveData rst 0 1 false)
  , checkEq "after-reset/fin" (.error .invalidTransition)
      (RecvStream.receiveData rst 0 0 true)
  , checkEq "after-reset/zero-length" (.error .invalidTransition)
      (RecvStream.receiveData rst 0 0 false)
  , checkEq "after-reset/reset" (.error .invalidTransition)
      (RecvStream.receiveReset rst code2 5)
  , checkEq "after-reset/reset-new-final-size" (.error .invalidTransition)
      (RecvStream.receiveReset rst code2 3)
  , checkEq "after-reset/chained-data" (.error .invalidTransition)
      (match RecvStream.receiveReset fresh code1 0 with
       | .ok s' => RecvStream.receiveData s' 0 1 false
       | .error e => .error e)
  , checkEq "after-reset/chained-reset" (.error .invalidTransition)
      (match RecvStream.receiveReset fresh code1 0 with
       | .ok s' => RecvStream.receiveReset s' code2 0
       | .error e => .error e)
  , checkEq "data-read/data" (.error .invalidTransition)
      (RecvStream.receiveData read 0 1 false)
  , checkEq "data-read/reset" (.error .invalidTransition)
      (RecvStream.receiveReset read code1 5)
  -- Valid controls: open states still accept data and reset.
  , checkEq "control/open-recv-data" (.ok (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  , checkEq "control/open-recv-reset" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (RecvStream.receiveReset fresh code1 0)
  , checkEq "control/size-known-data" (.ok (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 0 5 false)
  ]

def groups : List CheckGroup :=
  [ { name := "streamreceive/transitions", cases := transitionCases }
  , { name := "streamreceive/final-size", cases := finalSizeCases }
  , { name := "streamreceive/limit", cases := limitCases }
  , { name := "streamreceive/reset", cases := resetCases }
  , { name := "streamreceive/terminal-refusal", cases := terminalRefusalCases }
  ]

end StreamReceive
end Vectors
end QuicCheck
