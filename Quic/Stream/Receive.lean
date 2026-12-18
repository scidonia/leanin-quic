import Quic.Error
import Quic.Varint

/-!
# Receiving stream state machine (RFC 9000 §3.2)

A receiving stream starts in `RecvState.recv`. Accepted stream data advances `highestOffset`
monotonically and must stay within both the per-stream `maxData` limit and any known final size.
A FIN fixes the final size and moves the stream into `RecvState.sizeKnown`; later stream data is
still accepted while its end offset does not exceed that known final size, so overlapping and
out-of-order retransmissions are handled without regressing the state. A RESET_STREAM fixes the
final size consistently with a FIN and with the data already received, records the application
error code, and moves the stream into the terminal `RecvState.reset` state.

`RecvState.data` names the RFC's Data Recvd state and `RecvState.dataRecvd` names the RFC's
Data Read state. Because this core carries no reassembly buffer or application-read bookkeeping,
no transition enters either state; `RecvState.data` accepts duplicate in-limit data and
`RecvState.dataRecvd` accepts no further data or reset.

Every transition returns `Except StreamError RecvStream`. A refusal leaves the caller's state
untouched: data beyond the known final size or the receive limit is refused, and all data and
RESET_STREAM frames are refused once the stream is in the terminal reset state.
-/

namespace Quic

/-- The RFC 9000 §3.2 receiving states of a QUIC stream. -/
inductive RecvState where
  | recv
  | sizeKnown
  | data
  | dataRecvd
  | reset
  deriving Repr, DecidableEq, BEq

/-- State of the receiving half of a QUIC stream.

`highestOffset` is the largest end offset of stream data received so far, `finalSize` records
the final size fixed by FIN or RESET_STREAM, `maxData` is the local per-stream receive limit,
and `resetCode` records the application error code once the stream has been reset. -/
structure RecvStream where
  state : RecvState
  highestOffset : Nat
  finalSize : Option Nat
  maxData : Nat
  resetCode : Option Varint
  deriving Repr, DecidableEq, BEq

namespace RecvStream

/-- Receive `len` bytes at stream `offset`, optionally with FIN.

Data is accepted in the open `.recv`, `.sizeKnown` and `.data` states. The new highest offset
must not exceed the stream's `maxData` limit, otherwise the transition is refused with
`.flowControlExceeded`. When a final size is already known, data whose end offset would exceed
it or a FIN whose end offset differs from it is refused with `.finalSizeMismatch`; accepted data
within the final size preserves it, and the stream enters `.sizeKnown` on FIN. A FIN without a
recorded final size fixes it at the new end offset, which must not be below data already
received. Reset and Data Read are terminal and refuse further data with `.invalidTransition`. -/
def receiveData (s : RecvStream) (offset len : Nat) (fin : Bool) :
    Except StreamError RecvStream :=
  match s.state with
  | .reset | .dataRecvd => .error .invalidTransition
  | .recv | .sizeKnown | .data =>
      let endOffset := offset + len
      let highest := max s.highestOffset endOffset
      match s.finalSize with
      | some f =>
          if f < endOffset then
            .error .finalSizeMismatch
          else if f < highest then
            .error .finalSizeMismatch
          else if fin then
            if endOffset = f then
              if s.maxData < highest then
                .error .flowControlExceeded
              else
                let nextState :=
                  match s.state with
                  | .data => .data
                  | _ => .sizeKnown
                .ok { s with state := nextState, highestOffset := highest }
            else
              .error .finalSizeMismatch
          else if s.maxData < highest then
            .error .flowControlExceeded
          else
            let nextState :=
              match s.state with
              | .data => .data
              | _ => .sizeKnown
            .ok { s with state := nextState, highestOffset := highest }
      | none =>
          if fin then
            if endOffset < s.highestOffset then
              .error .finalSizeMismatch
            else if s.maxData < endOffset then
              .error .flowControlExceeded
            else
              let nextState :=
                match s.state with
                | .data => .data
                | _ => .sizeKnown
              .ok { s with state := nextState, highestOffset := endOffset,
                            finalSize := some endOffset }
          else
            if s.maxData < highest then
              .error .flowControlExceeded
            else
              let nextState :=
                match s.state with
                | .data => .data
                | .sizeKnown => .sizeKnown
                | _ => .recv
              .ok { s with state := nextState, highestOffset := highest }

/-- Receive a RESET_STREAM frame with application error code `code` and final size `finalSize`.

The final size must not exceed the receive limit or fall below the highest offset already
received, and must agree with any final size already fixed by FIN; otherwise the transition is
refused with `.flowControlExceeded` or `.finalSizeMismatch`. An accepted reset enters the
terminal `.reset` state and records the code. Resetting an already reset stream (or one in the
terminal Data Read state) is refused with `.invalidTransition`. -/
def receiveReset (s : RecvStream) (code : Varint) (finalSize : Nat) :
    Except StreamError RecvStream :=
  match s.state with
  | .reset | .dataRecvd => .error .invalidTransition
  | .recv | .sizeKnown | .data =>
      if s.maxData < finalSize then
        .error .flowControlExceeded
      else if s.highestOffset > finalSize then
        .error .finalSizeMismatch
      else
        match s.finalSize with
        | some f =>
            if f = finalSize then
              .ok { s with state := .reset, finalSize := some finalSize,
                            resetCode := some code }
            else
              .error .finalSizeMismatch
        | none =>
            .ok { s with state := .reset, finalSize := some finalSize,
                          resetCode := some code }

end RecvStream

end Quic
