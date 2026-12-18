import Quic.Error
import Quic.Varint

/-!
# Sending stream state machine (RFC 9000 §3.1)

A sending stream starts in `SendState.ready`. Sending stream bytes moves an open stream into
`SendState.send`; setting FIN fixes the final size and moves it into `SendState.sent` (the
RFC's Data Sent state). Sending a RESET_STREAM moves a stream in `.ready`, `.send` or `.sent`
into the terminal `SendState.reset` state, preserving any final size already fixed by FIN.
`SendState.data` names the RFC's Data Recvd state; because this core carries no ACK bookkeeping,
no transition enters it. Data Recvd is terminal: it accepts no further sends, resets are
refused there, and STOP_SENDING is ignored.

Every transition returns `Except StreamError SendStream`. A refusal leaves the caller's state
untouched: nothing is stored for bytes whose offset would exceed the stream's `maxData` limit,
and stream data or FIN is refused once FIN has been sent or the stream has been reset.
-/

namespace Quic

/-- The RFC 9000 §3.1 sending states of a QUIC stream. -/
inductive SendState where
  | ready
  | send
  | data
  | sent
  | reset
  deriving Repr, DecidableEq, BEq

/-- State of the sending half of a QUIC stream.

`nextOffset` is the offset at which the next stream byte would be written, `finalSize` records
the final size fixed by FIN or RESET_STREAM, `maxData` is the peer-granted per-stream send limit,
and `resetCode` records the application error code once the stream has been reset. -/
structure SendStream where
  state : SendState
  nextOffset : Nat
  finalSize : Option Nat
  maxData : Nat
  resetCode : Option Varint
  deriving Repr, DecidableEq, BEq

namespace SendStream

/-- Send `len` bytes, optionally with FIN.

Sending is allowed only from the open `ready` and `send` states. The resulting offset must not
exceed the stream's `maxData` limit; otherwise the transition is refused with
`.flowControlExceeded`. A FIN fixes `finalSize` at the new offset and enters `.sent`; without
FIN the stream stays open in `.send` and any existing `finalSize` is preserved. -/
def send (s : SendStream) (len : Nat) (fin : Bool) : Except StreamError SendStream :=
  match s.state with
  | .ready | .send =>
      let next := s.nextOffset + len
      if s.maxData < next then
        .error .flowControlExceeded
      else
        if fin then
          .ok { s with state := .sent, nextOffset := next, finalSize := some next }
        else
          .ok { s with state := .send, nextOffset := next }
  | .data | .sent | .reset =>
      .error .invalidTransition

/-- Reset the stream with application error code `code`.

A stream in `.ready`, `.send` or `.sent` transitions to the terminal `.reset` state. A final
size fixed by an earlier FIN is preserved; otherwise the final size is fixed at the current
`nextOffset`. Resetting a stream in `.reset` or `.data` (Data Recvd) is refused with
`.invalidTransition`. -/
def reset (s : SendStream) (code : Varint) : Except StreamError SendStream :=
  match s.state with
  | .ready | .send | .sent =>
      let finalSize :=
        match s.finalSize with
        | some f => some f
        | none => some s.nextOffset
      .ok { s with state := .reset, finalSize := finalSize, resetCode := some code }
  | .data | .reset => .error .invalidTransition

/-- Handle a received STOP_SENDING frame carrying application error code `code`.

Once the stream is already in `.reset` or `.data` (Data Recvd), STOP_SENDING is ignored and the
state is returned unchanged. Otherwise the sender is reset with the supplied code, as `reset`
does. -/
def onStopSending (s : SendStream) (code : Varint) : Except StreamError SendStream :=
  match s.state with
  | .reset | .data => .ok s
  | _ => reset s code

end SendStream

end Quic
