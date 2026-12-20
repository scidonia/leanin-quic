import QuicDriver.Types
import QuicDriver.Bridge
import QuicDriver.Loop
import QuicDriver.Carrier

/-!
# Loopback QUIC connection driver

Public root of `packages/quic-driver`: the typed driver errors and configuration types, the
opaque connection and server handles, and the client and server entry points over the pure `Quic`
connection engine, `QuicCrypto.primitives`, `QuicTls.adapter`, and the LeanIn UDP carrier.
-/
