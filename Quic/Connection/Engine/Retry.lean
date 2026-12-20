import Quic.Connection.Engine.Types
import Quic.Connection.Engine.Level
import Quic.Connection.Engine.Packet
import Quic.Connection.Engine.Handshake

/-!
# Client-side QUIC Retry handling (RFC 9001 §5.8)

This module verifies a server Retry packet's Retry Integrity Tag against the client's original
destination connection ID, validates the Retry header ordering for a client Initial, and adopts
the Retry connection ID and token: the active destination connection ID becomes the Retry Source
Connection ID, the original destination connection ID is preserved for transport-parameter
validation, new Initial keys are derived from the Retry Source Connection ID, and the recorded
Initial CRYPTO bytes are queued at offset zero with the adopted token so the next step emits a
fresh padded Initial packet at packet number zero. Server-side Retry generation is not part of
the pure engine.
-/

namespace Quic
namespace Connection
namespace Engine

/-- RFC 9001 §5.8 Retry Integrity Tag key for QUIC version 1. -/
def retryIntegrityKey : Bytes :=
  [0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a,
   0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e]

/-- RFC 9001 §5.8 Retry Integrity Tag nonce for QUIC version 1. -/
def retryIntegrityNonce : Bytes :=
  [0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63,
   0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb]

/-- The RFC 9001 §5.8 Retry Pseudo-Packet: the original destination connection ID length byte,
the original destination connection ID, and the Retry packet without its integrity tag. -/
def retryPseudoPacket (odcid retryPacketNoTag : Bytes) : Bytes :=
  [Varint.byteOf odcid.length] ++ odcid ++ retryPacketNoTag

/-- Compute the 16-byte Retry Integrity Tag over the Retry pseudo-packet with AES-128-GCM and
the RFC 9001 §5.8 key and nonce over an empty plaintext. Primitive failures propagate unchanged;
a primitive result of another length is refused with `.invalidOutputLength`. -/
def retryIntegrityTag (prim : CryptoPrimitives) (odcid retryPacketNoTag : Bytes) :
    Except CryptoError Bytes :=
  match prim.aeadSeal .aes128Gcm retryIntegrityKey retryIntegrityNonce
      (retryPseudoPacket odcid retryPacketNoTag) [] with
  | .error e => .error e
  | .ok tag =>
      if tag.length = 16 then .ok tag else .error .invalidOutputLength

/-- Verify a Retry Integrity Tag against `odcid` and the tag-less Retry packet bytes. A primitive
or output-length refusal maps to `ConnectionError.protection`; a size-16 tag that does not match
the expected tag maps to `.codec .invalidIntegrityTag`. -/
def verifyRetryIntegrityTag (prim : CryptoPrimitives) (odcid retryPacketNoTag tag : Bytes) :
    Except ConnectionError Unit :=
  match retryIntegrityTag prim odcid retryPacketNoTag with
  | .error e => .error (.protection (.crypto e))
  | .ok expected =>
      if tag == expected then .ok () else .error (.codec .invalidIntegrityTag)

/-- Validate a received Retry header for adoption by `state`: the endpoint must be a client in
the handshaking state with no prior Retry and no processed server Initial; the Retry Destination
Connection ID must equal the client's Initial Source Connection ID, the Retry Source Connection
ID must be non-empty and must not equal the original destination connection ID (RFC 9000
§17.2.5.2), the token must be non-empty, and the Retry Integrity Tag must verify against the
state's original destination connection ID. -/
def validateRetryPacket {S : Type} (prim : CryptoPrimitives) (state : State S)
    (header : LongHeader) (retryPacketNoTag : Bytes) : Except ConnectionError Unit :=
  if state.config.role != .client then
    .error .invalidState
  else if state.status != .handshaking then
    .error .invalidState
  else if state.retrySourceCid.isSome then
    .error .invalidState
  else if state.peerInitialScid != [] then
    .error .invalidState
  else if header.dcid != state.config.localInitialScid then
    .error (.codec .invalidHeader)
  else if header.scid = [] then
    .error (.codec .invalidCidLength)
  else if header.scid == state.originalDcid then
    .error (.codec .invalidHeader)
  else if header.token = [] then
    .error (.codec .invalidTokenLength)
  else
    verifyRetryIntegrityTag prim state.originalDcid retryPacketNoTag header.integrityTag

/-- Adopt a validated Retry: install Initial keys derived from the Retry Source Connection ID,
reset the Initial packet-number space and CRYPTO receive offset, set the active destination
connection ID and Retry Source Connection ID, record the Retry token, and queue the recorded
Initial CRYPTO bytes for resend from offset zero. Other packet-number spaces, keys, the stream
table, and the original destination connection ID are preserved. -/
def adoptRetryState {S : Type} (prim : CryptoPrimitives) (state : State S)
    (header : LongHeader) (retryPacketNoTag : Bytes) : Except ConnectionError (State S) :=
  match validateRetryPacket prim state header retryPacketNoTag with
  | .error e => .error e
  | .ok () =>
      match KeyTable.withInitialKeys prim header.scid state.config.role with
      | .error e => .error e
      | .ok freshKeys =>
          .ok
            { state with
                activeDcid := header.scid
                retrySourceCid := some header.scid
                initialSpace := PacketSpace.forConfig state.config .initial
                keys := state.keys.setAt .initial freshKeys.initial
                initialCryptoFed := 0
                initialToken := header.token
                initialCryptoData := []
                pendingCrypto :=
                  if state.initialCryptoData = [] then []
                  else [(.initial, state.initialCryptoData)] }

/-- Apply a decoded Retry packet: validate and adopt it, then flush the queued Initial CRYPTO
bytes so the caller receives a padded Initial resend carrying the adopted token and keys.
Malformed or partially decoded packets refuse with `.codec .invalidHeader`. -/
def applyRetryPacket {S : Type} (prim : CryptoPrimitives) (state : State S)
    (pkt : DecodedPacket) : Except ConnectionError (State S × List Action) :=
  match pkt.retryHeader, pkt.retryPacketNoTag with
  | some header, some retryPacketNoTag =>
      match adoptRetryState prim state header retryPacketNoTag with
      | .error e => .error e
      | .ok adopted => flushPendingCrypto prim adopted
  | _, _ => .error (.codec .invalidHeader)

end Engine
end Connection
end Quic
