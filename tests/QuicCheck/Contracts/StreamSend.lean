import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Stream.Send`

Public-API contract scenarios for the RFC 9000 §3.1 sending stream state machine:
(1) valid sends advance `nextOffset` monotonically within `maxData`, keep an open stream in
`.send` without FIN, and fix `finalSize` at the new offset in `.sent` on FIN;
(2) sends over `maxData` refuse with `.flowControlExceeded` and sends after FIN, Data Recvd or
reset refuse with `.invalidTransition`, with valid controls in the same runs;
(3) reset from `.ready`, `.send` or `.sent` enters terminal `.reset`, preserves or fixes the
final size, and refuses later send or reset, while reset from `.data` or `.reset` refuses with
`.invalidTransition`; STOP_SENDING resets an open stream with the supplied code and leaves
`.reset` or `.data` streams unchanged, with valid controls.
-/

namespace QuicCheck
namespace Contracts
namespace StreamSend

open Quic
open QuicCheck

private def stream (state : SendState) (nextOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) : SendStream :=
  { state, nextOffset, finalSize, maxData, resetCode }

private def v (n : Nat) (hn : n < 2 ^ 62) : Varint := ⟨n, hn⟩

private def okStream (s : SendStream) : Except StreamError SendStream := .ok s

private def errStream (e : StreamError) : Except StreamError SendStream := .error e

private def sendTwice (s : SendStream) (len1 : Nat) (fin1 : Bool) (len2 : Nat) (fin2 : Bool) :
    Except StreamError SendStream :=
  match SendStream.send s len1 fin1 with
  | .ok s1 => SendStream.send s1 len2 fin2
  | .error e => .error e

private def resetThenSend (s : SendStream) (code : Varint) (len : Nat) (fin : Bool) :
    Except StreamError SendStream :=
  match SendStream.reset s code with
  | .ok s1 => SendStream.send s1 len fin
  | .error e => .error e

private def resetThenReset (s : SendStream) (code1 code2 : Varint) :
    Except StreamError SendStream :=
  match SendStream.reset s code1 with
  | .ok s1 => SendStream.reset s1 code2
  | .error e => .error e

private def stopThenSend (s : SendStream) (code : Varint) (len : Nat) (fin : Bool) :
    Except StreamError SendStream :=
  match SendStream.onStopSending s code with
  | .ok s1 => SendStream.send s1 len fin
  | .error e => .error e

private def fresh : SendStream := stream .ready 0 none 100 none

/-- Scenario 1: valid send transitions and final-size bookkeeping.

Non-FIN sends from `.ready` and `.send` keep the stream open in `.send`, advance `nextOffset`
monotonically within `maxData`, and preserve the final-size field; FIN sends fix
`finalSize := some nextOffset` and enter `.sent`, including zero-length and exact-limit sends.
-/
def validTransitionsCases : List CheckCase :=
  [ -- Non-FIN from Ready and from Send.
    checkEq "send/ready-zero-bytes" (okStream (stream .send 0 none 100 none))
      (SendStream.send fresh 0 false)
  , checkEq "send/ready-10-bytes" (okStream (stream .send 10 none 100 none))
      (SendStream.send fresh 10 false)
  , checkEq "send/open-5-more-bytes" (okStream (stream .send 15 none 100 none))
      (SendStream.send (stream .send 10 none 100 none) 5 false)
  , checkEq "send/zero-length-on-open" (okStream (stream .send 10 none 100 none))
      (SendStream.send (stream .send 10 none 100 none) 0 false)
  , -- Exact-limit sends within maxData.
    checkEq "send/ready-exact-limit" (okStream (stream .send 100 none 100 none))
      (SendStream.send fresh 100 false)
  , checkEq "send/open-exact-limit-zero-fin" (okStream (stream .sent 100 (some 100) 100 none))
      (SendStream.send (stream .send 100 none 100 none) 0 true)
  , checkEq "send/ready-exact-limit-fin" (okStream (stream .sent 100 (some 100) 100 none))
      (SendStream.send fresh 100 true)
  , -- FIN from Ready and from Send fixes finalSize at the new offset and enters .sent.
    checkEq "send/ready-zero-fin" (okStream (stream .sent 0 (some 0) 100 none))
      (SendStream.send fresh 0 true)
  , checkEq "send/open-5-fin" (okStream (stream .sent 15 (some 15) 100 none))
      (SendStream.send (stream .send 10 none 100 none) 5 true)
  , -- Multi-step sends advance offset monotonically across calls.
    checkEq "send/ready-4-then-6" (okStream (stream .send 10 none 100 none))
      (sendTwice fresh 4 false 6 false)
  , checkEq "send/ready-4-then-6-fin" (okStream (stream .sent 10 (some 10) 100 none))
      (sendTwice fresh 4 false 6 true)
  , checkEq "send/ready-0-then-0-fin" (okStream (stream .sent 0 (some 0) 100 none))
      (sendTwice fresh 0 false 0 true)
  , -- Non-FIN preserves a recorded final size while staying open.
    checkEq "send/non-fin-preserves-final-size"
      (okStream (stream .send 8 (some 8) 100 none))
      (SendStream.send (stream .send 5 (some 8) 100 none) 3 false)
  -- Valid control: fields unrelated to the transition stay intact with a non-default limit.
  , checkEq "control/ready-7-bytes-max-50" (okStream (stream .send 7 none 50 none))
      (SendStream.send (stream .ready 0 none 50 none) 7 false)
  ]

/-- Scenario 2: flow-control and terminal refusals with valid controls.

Sends whose new offset exceeds `maxData` refuse with `.flowControlExceeded`; sends from `.sent`
(after FIN), `.data` (Data Recvd) and `.reset` refuse with `.invalidTransition`. The refused
stream value still accepts a valid transition within the limit in the same run.
-/
def refusalCases : List CheckCase :=
  let sent := stream .sent 20 (some 20) 100 none
  let dat := stream .data 20 (some 20) 100 none
  let rst := stream .reset 20 (some 20) 100 (some (v 1 (by decide)))
  [ -- Per-stream maxData overrun, from Ready, from Send, and with FIN.
    checkEq "flow/ready-over-limit" (errStream .flowControlExceeded)
      (SendStream.send fresh 101 false)
  , checkEq "flow/ready-fin-over-limit" (errStream .flowControlExceeded)
      (SendStream.send fresh 101 true)
  , checkEq "flow/open-over-limit" (errStream .flowControlExceeded)
      (SendStream.send (stream .send 60 none 100 none) 41 false)
  , checkEq "flow/zero-max-data" (errStream .flowControlExceeded)
      (SendStream.send (stream .ready 0 none 0 none) 1 false)
  , -- Valid controls beside the overruns: exact limit and zero-length at zero limit.
    checkEq "control/flow-exact-limit" (okStream (stream .send 100 none 100 none))
      (SendStream.send fresh 100 false)
  , checkEq "control/flow-open-exact-limit" (okStream (stream .send 100 none 100 none))
      (SendStream.send (stream .send 60 none 100 none) 40 false)
  , checkEq "control/flow-zero-max-zero-len" (okStream (stream .send 0 none 0 none))
      (SendStream.send (stream .ready 0 none 0 none) 0 false)
  , checkEq "control/flow-refused-value-still-accepts"
      (okStream (stream .send 70 none 100 none))
      (SendStream.send (stream .send 60 none 100 none) 10 false)
  , -- Sends after FIN (Data Sent).
    checkEq "terminal/sent-data" (errStream .invalidTransition)
      (SendStream.send sent 1 false)
  , checkEq "terminal/sent-fin" (errStream .invalidTransition)
      (SendStream.send sent 0 true)
  , checkEq "terminal/sent-zero-length" (errStream .invalidTransition)
      (SendStream.send sent 0 false)
  , checkEq "terminal/after-fin-send" (errStream .invalidTransition)
      (sendTwice fresh 5 true 1 false)
  , checkEq "terminal/after-fin-fin" (errStream .invalidTransition)
      (sendTwice fresh 5 true 0 true)
  , -- Sends after Data Recvd.
    checkEq "terminal/data-data" (errStream .invalidTransition)
      (SendStream.send dat 1 false)
  , checkEq "terminal/data-fin" (errStream .invalidTransition)
      (SendStream.send dat 0 true)
  , checkEq "terminal/data-zero-length" (errStream .invalidTransition)
      (SendStream.send dat 0 false)
  , -- Sends after reset.
    checkEq "terminal/reset-data" (errStream .invalidTransition)
      (SendStream.send rst 1 false)
  , checkEq "terminal/reset-fin" (errStream .invalidTransition)
      (SendStream.send rst 0 true)
  , checkEq "terminal/reset-zero-length" (errStream .invalidTransition)
      (SendStream.send rst 0 false)
  , -- Valid controls in the same run: the open states still accept sends.
    checkEq "control/ready-open-send" (okStream (stream .send 5 none 100 none))
      (SendStream.send fresh 5 false)
  , checkEq "control/send-open-send" (okStream (stream .send 25 none 100 none))
      (SendStream.send (stream .send 20 none 100 none) 5 false)
  , checkEq "control/ready-fin" (okStream (stream .sent 5 (some 5) 100 none))
      (SendStream.send fresh 5 true)
  ]

/-- Scenario 3: reset and STOP_SENDING behavior with valid controls.

Reset from `.ready`, `.send` or `.sent` enters terminal `.reset` with the supplied code,
preserves a final size already fixed by FIN, or fixes one at `nextOffset`; repeated reset and
later sends refuse with `.invalidTransition`, and reset from terminal `.data` or `.reset`
refuses with `.invalidTransition`. STOP_SENDING resets an open stream with the supplied code
and leaves `.reset` or `.data` streams unchanged (and the returned `.data` stream still refuses
sends).
-/
def resetAndStopSendingCases : List CheckCase :=
  let code1 := v 1 (by decide)
  let code2 := v 2 (by decide)
  let code3 := v 3 (by decide)
  let sent := stream .sent 20 (some 20) 100 none
  let dat := stream .data 20 (some 20) 100 none
  let rst := stream .reset 20 (some 20) 100 (some code1)
  [ -- Reset from each non-reset state.
    checkEq "reset/ready" (okStream (stream .reset 0 (some 0) 100 (some code1)))
      (SendStream.reset fresh code1)
  , checkEq "reset/send-fixes-final-size" (okStream (stream .reset 15 (some 15) 100 (some code2)))
      (SendStream.reset (stream .send 15 none 100 none) code2)
  , checkEq "reset/sent-preserves-final-size"
      (okStream (stream .reset 20 (some 20) 100 (some code3)))
      (SendStream.reset sent code3)
  , checkEq "reset/data-refused" (errStream .invalidTransition)
      (SendStream.reset dat code2)
  , -- Reset is terminal: repeated reset and later send refuse.
    checkEq "reset/already-reset-refused" (errStream .invalidTransition)
      (SendStream.reset rst code2)
  , checkEq "reset/then-reset-refused" (errStream .invalidTransition)
      (resetThenReset fresh code1 code2)
  , checkEq "reset/then-send-data-refused" (errStream .invalidTransition)
      (resetThenSend fresh code1 1 false)
  , checkEq "reset/then-send-fin-refused" (errStream .invalidTransition)
      (resetThenSend fresh code1 0 true)
  , -- STOP_SENDING resets open streams with the supplied code and preserves final size.
    checkEq "stop/ready" (okStream (stream .reset 0 (some 0) 100 (some code1)))
      (SendStream.onStopSending fresh code1)
  , checkEq "stop/send" (okStream (stream .reset 15 (some 15) 100 (some code2)))
      (SendStream.onStopSending (stream .send 15 none 100 none) code2)
  , checkEq "stop/sent-preserves-final-size"
      (okStream (stream .reset 20 (some 20) 100 (some code3)))
      (SendStream.onStopSending sent code3)
  , checkEq "stop/data-unchanged" (okStream dat)
      (SendStream.onStopSending dat code2)
  , checkEq "stop/data-no-subsequent-send" (errStream .invalidTransition)
      (stopThenSend dat code2 0 false)
  , -- STOP_SENDING on an already-reset stream is ignored and leaves it unchanged.
    checkEq "stop/already-reset-unchanged" (okStream rst)
      (SendStream.onStopSending rst code2)
  , checkEq "stop/already-reset-no-send" (errStream .invalidTransition)
      (stopThenSend rst code2 0 false)
  -- Valid controls: distinct error codes are recorded, and reset preserves maxData.
  , checkEq "control/stop-distinct-code" (okStream (stream .reset 0 (some 0) 100 (some code2)))
      (SendStream.onStopSending fresh code2)
  , checkEq "control/reset-preserves-max-data"
      (okStream (stream .reset 5 (some 5) 50 (some code1)))
      (SendStream.reset (stream .send 5 none 50 none) code1)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/streamsend/valid-transitions", cases := validTransitionsCases }
  , { name := "contract/streamsend/refusals", cases := refusalCases }
  , { name := "contract/streamsend/reset-stop-sending", cases := resetAndStopSendingCases }
  ]

end StreamSend
end Contracts
end QuicCheck
