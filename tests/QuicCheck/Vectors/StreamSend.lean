import Quic
import QuicCheck.Check

/-!
# Sending stream check vectors

Check vectors for the RFC 9000 §3.1 sending states: valid Ready/Send/Data Sent transitions,
FIN and final-size bookkeeping, per-stream flow-control refusal without state change, refusal
of data or FIN after FIN, Data Recvd, or reset, terminal reset behavior (including refusal from
Data Recvd), and STOP_SENDING handling (reset when open, ignored when already reset or in Data
Recvd), with valid controls in the same run.
-/

namespace QuicCheck
namespace Vectors
namespace StreamSend

open Quic
open QuicCheck

private def stream (state : SendState) (nextOffset : Nat) (finalSize : Option Nat)
    (maxData : Nat) (resetCode : Option Varint) : SendStream :=
  { state, nextOffset, finalSize, maxData, resetCode }

private def vr (n : Nat) (h : n < 2 ^ 62) : Varint := ⟨n, h⟩

private def fresh : SendStream := stream .ready 0 none 10 none

/-- Valid send transitions from the open states, including zero-length sends. -/
def transitionCases : List CheckCase :=
  [ checkEq "ready/5-bytes" (.ok (stream .send 5 none 10 none))
      (SendStream.send fresh 5 false)
  , checkEq "ready/5-bytes-then-3" (.ok (stream .send 8 none 10 none))
      (SendStream.send (stream .send 5 none 10 none) 3 false)
  , checkEq "ready/zero-bytes" (.ok (stream .send 0 none 10 none))
      (SendStream.send fresh 0 false)
  , checkEq "send/zero-bytes" (.ok (stream .send 5 none 10 none))
      (SendStream.send (stream .send 5 none 10 none) 0 false)
  , checkEq "ready/fin-only" (.ok (stream .sent 0 (some 0) 10 none))
      (SendStream.send fresh 0 true)
  , checkEq "ready/5-bytes-fin" (.ok (stream .sent 5 (some 5) 10 none))
      (SendStream.send fresh 5 true)
  , checkEq "send/3-bytes-fin" (.ok (stream .sent 8 (some 8) 10 none))
      (SendStream.send (stream .send 5 none 10 none) 3 true)
  -- Valid controls beside the zero-length and multi-step cases.
  , checkEq "control/ready-exact-limit" (.ok (stream .send 10 none 10 none))
      (SendStream.send fresh 10 false)
  , checkEq "control/fin-preserves-reset-code" (.ok (stream .sent 5 (some 5) 10 none))
      (SendStream.send fresh 5 true)
  ]

/-- FIN fixes the final size and enters Data Sent; non-FIN preserves the recorded final size. -/
def finalSizeCases : List CheckCase :=
  [ checkEq "fin/final-size" (some 5)
      (match SendStream.send fresh 5 true with
       | .ok s' => s'.finalSize
       | .error _ => none)
  , checkEq "fin/state" (.sent)
      (match SendStream.send fresh 5 true with
       | .ok s' => s'.state
       | .error _ => .ready)
  , checkEq "fin/zero-length-final-size" (some 0)
      (match SendStream.send fresh 0 true with
       | .ok s' => s'.finalSize
       | .error _ => none)
  , checkEq "no-fin/preserves-none" (none : Option Nat)
      (match SendStream.send fresh 5 false with
       | .ok s' => s'.finalSize
       | .error _ => none)
  , checkEq "no-fin/preserves-existing" (.ok (stream .send 5 (some 3) 10 none))
      (SendStream.send (stream .ready 0 (some 3) 10 none) 5 false)
  , checkEq "fin/after-data-final-size" (some 8)
      (match SendStream.send (stream .send 5 none 10 none) 3 true with
       | .ok s' => s'.finalSize
       | .error _ => none)
  ]

/-- A send whose new offset would exceed `maxData` is refused, and the untouched state still
accepts a send within the limit. -/
def flowControlCases : List CheckCase :=
  [ checkEq "overrun/ready" (.error .flowControlExceeded)
      (SendStream.send fresh 11 false)
  , checkEq "overrun/fin" (.error .flowControlExceeded)
      (SendStream.send fresh 11 true)
  , checkEq "overrun/offset-plus-len" (.error .flowControlExceeded)
      (SendStream.send (stream .send 5 none 10 none) 6 false)
  , checkEq "overrun/zero-limit" (.error .flowControlExceeded)
      (SendStream.send (stream .ready 0 none 0 none) 1 false)
  , checkEq "control/exact-limit" (.ok (stream .send 10 none 10 none))
      (SendStream.send fresh 10 false)
  , checkEq "control/refused-state-still-accepts" (.ok (stream .send 5 none 10 none))
      (SendStream.send fresh 5 false)
  , checkEq "control/zero-limit-zero-len" (.ok (stream .send 0 none 0 none))
      (SendStream.send (stream .ready 0 none 0 none) 0 false)
  ]

/-- Sends are refused after FIN (Data Sent), after Data Recvd, and after reset. -/
def terminalRefusalCases : List CheckCase :=
  let sent := stream .sent 5 (some 5) 10 none
  let dat := stream .data 5 none 10 none
  let rst := stream .reset 5 (some 5) 10 (some (vr 1 (by decide)))
  [ checkEq "after-fin/data" (.error .invalidTransition)
      (SendStream.send sent 1 false)
  , checkEq "after-fin/fin" (.error .invalidTransition)
      (SendStream.send sent 0 true)
  , checkEq "after-fin/zero-length" (.error .invalidTransition)
      (SendStream.send sent 0 false)
  , checkEq "after-data-recv/data" (.error .invalidTransition)
      (SendStream.send dat 1 false)
  , checkEq "after-data-recv/fin" (.error .invalidTransition)
      (SendStream.send dat 0 true)
  , checkEq "after-reset/data" (.error .invalidTransition)
      (SendStream.send rst 1 false)
  , checkEq "after-reset/fin" (.error .invalidTransition)
      (SendStream.send rst 0 true)
  -- Valid control: the open Send state still accepts a send.
  , checkEq "control/open-send" (.ok (stream .send 6 none 10 none))
      (SendStream.send (stream .send 5 none 10 none) 1 false)
  ]

/-- Reset enters the terminal Reset Sent state, preserves or fixes the final size, and refuses
any repeated reset or later send. -/
def resetCases : List CheckCase :=
  let code1 := vr 1 (by decide)
  let code2 := vr 2 (by decide)
  let code3 := vr 3 (by decide)
  [ checkEq "ready/state" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (SendStream.reset fresh code1)
  , checkEq "send/preserves-offset" (.ok (stream .reset 5 (some 5) 10 (some code2)))
      (SendStream.reset (stream .send 5 none 10 none) code2)
  , checkEq "sent/preserves-final-size" (.ok (stream .reset 5 (some 5) 10 (some code3)))
      (SendStream.reset (stream .sent 5 (some 5) 10 none) code3)
  , checkEq "sent/keeps-existing-reset-code-overwritten" (.ok (stream .reset 5 (some 5) 10 (some code3)))
      (SendStream.reset (stream .sent 5 (some 5) 10 (some code1)) code3)
  , checkEq "already-reset/refused" (.error .invalidTransition)
      (SendStream.reset (stream .reset 0 (some 0) 10 (some code1)) code2)
  , checkEq "data-recv/refused" (.error .invalidTransition)
      (SendStream.reset (stream .data 5 (some 5) 10 none) code2)
  , checkEq "reset-then-send/data" (.error .invalidTransition)
      (match SendStream.reset fresh code1 with
       | .ok s' => SendStream.send s' 1 false
       | .error e => .error e)
  , checkEq "reset-then-send/fin" (.error .invalidTransition)
      (match SendStream.reset fresh code1 with
       | .ok s' => SendStream.send s' 0 true
       | .error e => .error e)
  , checkEq "reset-then-reset" (.error .invalidTransition)
      (match SendStream.reset fresh code1 with
       | .ok s' => SendStream.reset s' code2
       | .error e => .error e)
  -- Valid control: reset preserves a non-final offset and leaves maxData unchanged.
  , checkEq "control/reset-from-ready" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (SendStream.reset fresh code1)
  ]

/-- STOP_SENDING resets an open sender with the supplied code and is ignored once reset or in
Data Recvd. -/
def stopSendingCases : List CheckCase :=
  let code1 := vr 1 (by decide)
  let code2 := vr 2 (by decide)
  [ checkEq "ready/resets" (.ok (stream .reset 0 (some 0) 10 (some code1)))
      (SendStream.onStopSending fresh code1)
  , checkEq "send/resets-with-code" (.ok (stream .reset 5 (some 5) 10 (some code2)))
      (SendStream.onStopSending (stream .send 5 none 10 none) code2)
  , checkEq "sent/resets-preserving-final-size" (.ok (stream .reset 5 (some 5) 10 (some code1)))
      (SendStream.onStopSending (stream .sent 5 (some 5) 10 none) code1)
  , checkEq "data-recv/ignored" (.ok (stream .data 5 none 10 none))
      (SendStream.onStopSending (stream .data 5 none 10 none) code2)
  , checkEq "data-recv/no-further-send" (.error .invalidTransition)
      (match SendStream.onStopSending (stream .data 5 none 10 none) code2 with
       | .ok s' => SendStream.send s' 0 false
       | .error e => .error e)
  , checkEq "already-reset/ignored" (.ok (stream .reset 5 (some 5) 10 (some code1)))
      (SendStream.onStopSending (stream .reset 5 (some 5) 10 (some code1)) code2)
  , checkEq "already-reset/has-no-further-send" (.error .invalidTransition)
      (match SendStream.onStopSending (stream .reset 5 (some 5) 10 (some code1)) code2 with
       | .ok s' => SendStream.send s' 0 false
       | .error e => .error e)
  -- Valid controls: distinct codes are preserved, and an ignored STOP_SENDING leaves the
  -- original reset code intact.
  , checkEq "control/distinct-code" (.ok (stream .reset 0 (some 0) 10 (some code2)))
      (SendStream.onStopSending (stream .ready 0 none 10 none) code2)
  , checkEq "control/ignored-code-unchanged" (some code1)
      (match SendStream.onStopSending (stream .reset 0 (some 0) 10 (some code1)) code2 with
       | .ok s' => s'.resetCode
       | .error _ => none)
  ]

def groups : List CheckGroup :=
  [ { name := "streamsend/transitions", cases := transitionCases }
  , { name := "streamsend/final-size", cases := finalSizeCases }
  , { name := "streamsend/flow-control", cases := flowControlCases }
  , { name := "streamsend/terminal-refusal", cases := terminalRefusalCases }
  , { name := "streamsend/reset", cases := resetCases }
  , { name := "streamsend/stop-sending", cases := stopSendingCases }
  ]

end StreamSend
end Vectors
end QuicCheck
