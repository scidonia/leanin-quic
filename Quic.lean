/-!
# `Quic`

The root module of the QUIC package. It defines no values yet: the variable-length integer and
frame codecs, packet protection, stream and connection state machines, recovery decisions and
proofs arrive with the protocol work, in the order `ROADMAP.md` records.

This module imports nothing, so a consumer that needs only the core types takes no adapter, no
runtime, and no socket with them. The pure core imports no `LeanIn` and no `Std.Async`, and
opens no socket; the LeanIn carrier is planned as a separate package under `packages/`.
-/
