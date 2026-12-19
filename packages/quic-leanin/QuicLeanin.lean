import QuicLeanin.Types
import QuicLeanin.Endpoint
import QuicLeanin.Driver
import QuicLeanin.Demux
import QuicLeanin.Loop
import QuicLeanin.Carrier

/-!
# LeanIn QUIC carrier

Public root of `packages/quic-leanin`: the injectable datagram endpoint seam, the pure driver over
`Quic.Connection.Engine`, the server demultiplexer, the owner-lane carrier loop, and the opaque
connection, server, and stream handles exposed by `Client.start` and `Server.start`.
-/
