import QuicLeanin.Types
import QuicLeanin.Endpoint
import QuicLeanin.Driver
import QuicLeanin.Loop
import QuicLeanin.Carrier

/-!
# LeanIn QUIC carrier

Public root of `packages/quic-leanin`: the injectable datagram endpoint seam, the pure driver over
`Quic.Connection.Engine`, the owner-lane carrier loop, and the opaque connection handle exposed by
`Client.start`.
-/
