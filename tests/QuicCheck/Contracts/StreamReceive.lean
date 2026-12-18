import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Stream.Receive`

Public-API contract scenarios for the RFC 9000 §3.2 receiving stream state machine:
(1) accepted data advances `highestOffset` monotonically within `maxData` and any known final
size, and FIN fixes the final size and enters `.sizeKnown` while later in-size data is accepted;
(2) data beyond the known final size or a mismatched FIN refuses with `.finalSizeMismatch`,
receiving past `maxData` refuses with `.flowControlExceeded`, and data or RESET_STREAM in the
terminal reset or Data Read states refuses with `.invalidTransition`, with valid controls in the
same runs;
(3) RESET_STREAM fixes the final size consistently with received data, the receive limit and
any recorded FIN, records the error code, enters terminal `.reset` and refuses later data or
reset, with valid controls.
-/

namespace QuicCheck
namespace Contracts
namespace StreamReceive

open Quic
open QuicCheck

private def stream (state : RecvState) (highestOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) : RecvStream :=
  { state, highestOffset, finalSize, maxData, resetCode }

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint := ⟨n, hn⟩

private def okStream (s : RecvStream) : Except StreamError RecvStream := .ok s

private def errStream (e : StreamError) : Except StreamError RecvStream := .error e

private def receiveTwice (s : RecvStream) (off1 len1 : Nat) (fin1 : Bool)
    (off2 len2 : Nat) (fin2 : Bool) : Except StreamError RecvStream :=
  match RecvStream.receiveData s off1 len1 fin1 with
  | .ok s1 => RecvStream.receiveData s1 off2 len2 fin2
  | .error e => .error e

private def resetThenData (s : RecvStream) (code : Varint) (finalSize : Nat)
    (off len : Nat) (fin : Bool) : Except StreamError RecvStream :=
  match RecvStream.receiveReset s code finalSize with
  | .ok s1 => RecvStream.receiveData s1 off len fin
  | .error e => .error e

private def resetThenReset (s : RecvStream) (code1 : Varint) (finalSize1 : Nat)
    (code2 : Varint) (finalSize2 : Nat) : Except StreamError RecvStream :=
  match RecvStream.receiveReset s code1 finalSize1 with
  | .ok s1 => RecvStream.receiveReset s1 code2 finalSize2
  | .error e => .error e

private def fresh : RecvStream := stream .recv 0 none 10 none

/-- Scenario 1: data/FIN reception and final-size bookkeeping.

Data advances `highestOffset` monotonically across in-order, out-of-order, overlapping,
zero-length and exact-limit reception; FIN fixes the final size and enters `.sizeKnown`, and
later data within that known final size is still accepted while preserving the final size.
-/
def dataFinCases : List CheckCase :=
  [ -- In-order, out-of-order, overlapping, zero-length and exact-limit data.
    checkEq "data/in-order-5" (okStream (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  , checkEq "data/out-of-order-high" (okStream (stream .recv 8 none 10 none))
      (RecvStream.receiveData fresh 5 3 false)
  , checkEq "data/overlap-lower-preserves" (okStream (stream .recv 5 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 1 2 false)
  , checkEq "data/overlap-extends" (okStream (stream .recv 7 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 3 4 false)
  , checkEq "data/zero-length" (okStream (stream .recv 5 none 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 0 false)
  , checkEq "data/exact-limit" (okStream (stream .recv 10 none 10 none))
      (RecvStream.receiveData fresh 0 10 false)
  , checkEq "data/in-order-4-then-6" (okStream (stream .recv 10 none 10 none))
      (receiveTwice fresh 0 4 false 4 6 false)
  , checkEq "control/zero-limit-zero-length" (okStream (stream .recv 0 none 0 none))
      (RecvStream.receiveData (stream .recv 0 none 0 none) 0 0 false)
  , -- FIN fixes the final size and enters .sizeKnown.
    checkEq "fin/fresh-5" (okStream (stream .sizeKnown 5 (some 5) 10 none))
      (RecvStream.receiveData fresh 0 5 true)
  , checkEq "fin/zero-length-at-offset" (okStream (stream .sizeKnown 5 (some 5) 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 0 true)
  , checkEq "fin/after-received-data" (okStream (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 3 true)
  , checkEq "fin/exact-limit" (okStream (stream .sizeKnown 10 (some 10) 10 none))
      (RecvStream.receiveData fresh 0 10 true)
  , checkEq "fin/matching-existing-final-size"
      (okStream (stream .sizeKnown 10 (some 10) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 5 (some 10) 10 none) 5 5 true)
  , -- Later in-size data after FIN is accepted and keeps the known final size.
    checkEq "size-known/later-data-within-final"
      (okStream (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 0 5 false)
  , checkEq "size-known/later-overlap-preserves"
      (okStream (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 2 3 false)
  , checkEq "size-known/no-fin-preserves-final-size"
      (okStream (stream .sizeKnown 7 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 5 (some 8) 10 none) 5 2 false)
  , checkEq "size-known/chained-after-fin"
      (okStream (stream .sizeKnown 5 (some 5) 10 none))
      (receiveTwice fresh 0 5 true 2 3 false)
  , -- Data Recvd accepts duplicate in-limit data and preserves its state.
    checkEq "data-recvd/duplicate-accepted" (okStream (stream .data 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .data 8 (some 8) 10 none) 0 8 false)
  -- Valid control: exact-limit data preceded by a FIN at the same size.
  , checkEq "control/fin-exact-then-dup" (okStream (stream .sizeKnown 10 (some 10) 10 none))
      (receiveTwice fresh 0 10 true 0 10 false)
  ]

/-- Scenario 2: final-size, limit and terminal refusals with valid controls.

Data beyond the known final size, conflicting FINs and FINs below received data refuse with
`.finalSizeMismatch`; receipt exceeding `maxData` refuses with `.flowControlExceeded`; data and
RESET_STREAM in terminal reset or Data Read refuse with `.invalidTransition`. Valid controls in
the same run still succeed.
-/
def refusalCases : List CheckCase :=
  let code1 := v 1 (by decide)
  let rst := stream .reset 5 (some 5) 10 (some code1)
  let read := stream .dataRecvd 5 (some 5) 10 none
  [ -- Final-size conflicts.
    checkEq "final-size/data-beyond-final"
      (errStream .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 3 (some 5) 10 none) 4 2 false)
  , checkEq "final-size/fin-beyond-final"
      (errStream .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 3 (some 5) 10 none) 5 1 true)
  , checkEq "final-size/fin-different-size"
      (errStream .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 5 (some 10) 10 none) 5 2 true)
  , checkEq "final-size/fin-smaller-than-existing"
      (errStream .finalSizeMismatch)
      (RecvStream.receiveData (stream .sizeKnown 0 (some 10) 10 none) 0 5 true)
  , checkEq "final-size/fin-below-highest-offset"
      (errStream .finalSizeMismatch)
      (RecvStream.receiveData (stream .recv 8 none 10 none) 0 5 true)
  , checkEq "final-size/chained-mismatched-fin"
      (errStream .finalSizeMismatch)
      (receiveTwice fresh 0 5 true 0 6 true)
  , -- Receive-limit overruns.
    checkEq "limit/data-over-limit" (errStream .flowControlExceeded)
      (RecvStream.receiveData fresh 0 11 false)
  , checkEq "limit/fin-over-limit" (errStream .flowControlExceeded)
      (RecvStream.receiveData fresh 0 11 true)
  , checkEq "limit/offset-plus-len-over-limit" (errStream .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 5 none 10 none) 5 6 false)
  , checkEq "limit/zero-limit-one-byte" (errStream .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 0 none 0 none) 0 1 false)
  , checkEq "limit/existing-highest-above-limit" (errStream .flowControlExceeded)
      (RecvStream.receiveData (stream .recv 11 none 10 none) 0 1 false)
  , -- Terminal reset refusals.
    checkEq "terminal/reset-data" (errStream .invalidTransition)
      (RecvStream.receiveData rst 0 1 false)
  , checkEq "terminal/reset-fin" (errStream .invalidTransition)
      (RecvStream.receiveData rst 0 0 true)
  , checkEq "terminal/reset-zero-length" (errStream .invalidTransition)
      (RecvStream.receiveData rst 0 0 false)
  , checkEq "terminal/reset-data-after-reset" (errStream .invalidTransition)
      (resetThenData fresh code1 0 0 1 false)
  , checkEq "terminal/reset-reset-after-reset" (errStream .invalidTransition)
      (resetThenReset fresh code1 0 code1 0)
  , -- Terminal Data Read refusals.
    checkEq "terminal/data-read-data" (errStream .invalidTransition)
      (RecvStream.receiveData read 0 1 false)
  , checkEq "terminal/data-read-reset" (errStream .invalidTransition)
      (RecvStream.receiveReset read code1 5)
  -- Valid controls in the same run: open states still accept data and reset.
  , checkEq "control/data-reaches-final-size" (okStream (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 3 (some 8) 10 none) 3 5 false)
  , checkEq "control/open-recv-data" (okStream (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  , checkEq "control/size-known-data" (okStream (stream .sizeKnown 8 (some 8) 10 none))
      (RecvStream.receiveData (stream .sizeKnown 8 (some 8) 10 none) 0 5 false)
  , checkEq "control/open-recv-reset" (okStream (stream .reset 0 (some 0) 10 (some code1)))
      (RecvStream.receiveReset fresh code1 0)
  ]

/-- Scenario 3: RESET_STREAM reception with valid controls.

An accepted reset fixes a final size consistent with received data, `maxData` and any recorded
FIN, records the supplied error code, enters terminal `.reset` and refuses later data or reset.
Inconsistent resets and resets on terminal streams refuse, with valid controls in the same run.
-/
def resetCases : List CheckCase :=
  let code1 := v 1 (by decide)
  let code2 := v 2 (by decide)
  [ checkEq "reset/recv" (okStream (stream .reset 0 (some 0) 10 (some code1)))
      (RecvStream.receiveReset fresh code1 0)
  , checkEq "reset/with-received-data" (okStream (stream .reset 5 (some 5) 10 (some code1)))
      (RecvStream.receiveReset (stream .recv 5 none 10 none) code1 5)
  , checkEq "reset/final-size-above-highest"
      (okStream (stream .reset 5 (some 10) 10 (some code1)))
      (RecvStream.receiveReset (stream .recv 5 none 10 none) code1 10)
  , checkEq "reset/matching-fin-final-size"
      (okStream (stream .reset 5 (some 8) 10 (some code2)))
      (RecvStream.receiveReset (stream .sizeKnown 5 (some 8) 10 none) code2 8)
  , checkEq "reset/from-data-state"
      (okStream (stream .reset 5 (some 5) 10 (some code1)))
      (RecvStream.receiveReset (stream .data 5 (some 5) 10 none) code1 5)
  , -- Inconsistent resets refuse without changing the state.
    checkEq "reset/conflicting-fin-final-size" (errStream .finalSizeMismatch)
      (RecvStream.receiveReset (stream .sizeKnown 5 (some 8) 10 none) code1 9)
  , checkEq "reset/final-size-below-highest" (errStream .finalSizeMismatch)
      (RecvStream.receiveReset (stream .recv 8 none 10 none) code1 5)
  , checkEq "reset/final-size-exceeds-limit" (errStream .flowControlExceeded)
      (RecvStream.receiveReset fresh code1 11)
  , -- Terminal states refuse further resets.
    checkEq "reset/already-reset-refused" (errStream .invalidTransition)
      (RecvStream.receiveReset (stream .reset 5 (some 5) 10 (some code1)) code2 5)
  , checkEq "reset/data-read-refused" (errStream .invalidTransition)
      (RecvStream.receiveReset (stream .dataRecvd 5 (some 5) 10 none) code1 5)
  , -- Accepted reset is terminal: later data and reset refuse.
    checkEq "reset/terminal-then-data" (errStream .invalidTransition)
      (resetThenData fresh code1 0 0 1 false)
  , checkEq "reset/terminal-then-reset" (errStream .invalidTransition)
      (resetThenReset fresh code1 0 code2 0)
  -- Valid controls: distinct code recorded, and open states accept data.
  , checkEq "control/distinct-code" (okStream (stream .reset 0 (some 3) 10 (some code2)))
      (RecvStream.receiveReset fresh code2 3)
  , checkEq "control/reset-preserves-max-data"
      (okStream (stream .reset 5 (some 5) 50 (some code1)))
      (RecvStream.receiveReset (stream .recv 5 none 50 none) code1 5)
  , checkEq "control/open-data-still-accepted" (okStream (stream .recv 5 none 10 none))
      (RecvStream.receiveData fresh 0 5 false)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/streamreceive/data-fin", cases := dataFinCases }
  , { name := "contract/streamreceive/refusals", cases := refusalCases }
  , { name := "contract/streamreceive/reset", cases := resetCases }
  ]

end StreamReceive
end Contracts
end QuicCheck
