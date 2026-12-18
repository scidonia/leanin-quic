import Quic
import QuicCheck.Check

/-!
# Stream ID check vectors

Low-two-bit classification of all four initiator/type classes (RFC 9000 §2.1), stream-ID
assembly and the 62-bit bound, sequential allocation, `MAX_STREAMS` refusal with state unchanged,
and the `2^60` index bound near the top of the stream-ID space, with valid controls in the same
run.
-/

namespace QuicCheck
namespace Vectors
namespace StreamId

open Quic
open QuicCheck

private def sid (value : Nat) (hv : value < 2 ^ 62) : StreamId := ⟨value, hv⟩

private def space (endpoint : Endpoint) (kind : StreamType) (nextIndex maxStreams : Nat) :
    StreamIdSpace :=
  { endpoint := endpoint, kind := kind, nextIndex := nextIndex, maxStreams := maxStreams }

private def allocation (endpoint : Endpoint) (kind : StreamType)
    (nextIndex maxStreams expectedValue : Nat)
    (hv : expectedValue < 2 ^ 62) : Except StreamError (StreamId × StreamIdSpace) :=
  .ok (⟨expectedValue, hv⟩,
    { endpoint := endpoint, kind := kind, nextIndex := nextIndex + 1,
      maxStreams := maxStreams })

/-- Low-two-bit classification for all four stream-ID classes. -/
def classificationCases : List CheckCase :=
  [ checkEq "client-bidi/0/value" 0 (sid 0 (by decide)).value
  , checkEq "client-bidi/0/initiator" .client (StreamId.initiator (sid 0 (by decide)))
  , checkEq "client-bidi/0/kind" .bidi (StreamId.kind (sid 0 (by decide)))
  , checkEq "client-bidi/0/index" 0 (StreamId.index (sid 0 (by decide)))
  , checkEq "server-bidi/1/initiator" .server (StreamId.initiator (sid 1 (by decide)))
  , checkEq "server-bidi/1/kind" .bidi (StreamId.kind (sid 1 (by decide)))
  , checkEq "server-bidi/1/index" 0 (StreamId.index (sid 1 (by decide)))
  , checkEq "client-uni/2/initiator" .client (StreamId.initiator (sid 2 (by decide)))
  , checkEq "client-uni/2/kind" .uni (StreamId.kind (sid 2 (by decide)))
  , checkEq "client-uni/2/index" 0 (StreamId.index (sid 2 (by decide)))
  , checkEq "server-uni/3/initiator" .server (StreamId.initiator (sid 3 (by decide)))
  , checkEq "server-uni/3/kind" .uni (StreamId.kind (sid 3 (by decide)))
  , checkEq "server-uni/3/index" 0 (StreamId.index (sid 3 (by decide)))
  -- Next index in each class: values 4..7 carry index 1 and keep their class bits.
  , checkEq "client-bidi/4/class" (.client, .bidi)
      (StreamId.initiator (sid 4 (by decide)), StreamId.kind (sid 4 (by decide)))
  , checkEq "client-bidi/4/index" 1 (StreamId.index (sid 4 (by decide)))
  , checkEq "server-bidi/5/class" (.server, .bidi)
      (StreamId.initiator (sid 5 (by decide)), StreamId.kind (sid 5 (by decide)))
  , checkEq "server-bidi/5/index" 1 (StreamId.index (sid 5 (by decide)))
  , checkEq "client-uni/6/class" (.client, .uni)
      (StreamId.initiator (sid 6 (by decide)), StreamId.kind (sid 6 (by decide)))
  , checkEq "client-uni/6/index" 1 (StreamId.index (sid 6 (by decide)))
  , checkEq "server-uni/7/class" (.server, .uni)
      (StreamId.initiator (sid 7 (by decide)), StreamId.kind (sid 7 (by decide)))
  , checkEq "server-uni/7/index" 1 (StreamId.index (sid 7 (by decide)))
  -- Top of the 62-bit space: max index 2^60 - 1, with valid controls.
  , checkEq "max/client-bidi/value" 4611686018427387900
      (sid 4611686018427387900 (by decide)).value
  , checkEq "max/client-bidi/class" (.client, .bidi)
      (StreamId.initiator (sid 4611686018427387900 (by decide)),
        StreamId.kind (sid 4611686018427387900 (by decide)))
  , checkEq "max/client-bidi/index" 1152921504606846975
      (StreamId.index (sid 4611686018427387900 (by decide)))
  , checkEq "max/server-uni/class" (.server, .uni)
      (StreamId.initiator (sid 4611686018427387903 (by decide)),
        StreamId.kind (sid 4611686018427387903 (by decide)))
  , checkEq "max/server-uni/index" 1152921504606846975
      (StreamId.index (sid 4611686018427387903 (by decide)))
  ]

/-- `ofParts` assembly for every class and its 62-bit index bound. -/
def ofPartsCases : List CheckCase :=
  [ checkEq "client-bidi/index-0" (.ok (sid 0 (by decide)))
      (StreamId.ofParts .client .bidi 0)
  , checkEq "server-bidi/index-0" (.ok (sid 1 (by decide)))
      (StreamId.ofParts .server .bidi 0)
  , checkEq "client-uni/index-0" (.ok (sid 2 (by decide)))
      (StreamId.ofParts .client .uni 0)
  , checkEq "server-uni/index-0" (.ok (sid 3 (by decide)))
      (StreamId.ofParts .server .uni 0)
  , checkEq "client-bidi/index-7" (.ok (sid 28 (by decide)))
      (StreamId.ofParts .client .bidi 7)
  , checkEq "server-bidi/index-7" (.ok (sid 29 (by decide)))
      (StreamId.ofParts .server .bidi 7)
  , checkEq "client-uni/index-7" (.ok (sid 30 (by decide)))
      (StreamId.ofParts .client .uni 7)
  , checkEq "server-uni/index-7" (.ok (sid 31 (by decide)))
      (StreamId.ofParts .server .uni 7)
  -- Maximum valid index 2^60 - 1 for each class.
  , checkEq "client-bidi/index-max" (.ok (sid 4611686018427387900 (by decide)))
      (StreamId.ofParts .client .bidi 1152921504606846975)
  , checkEq "server-bidi/index-max" (.ok (sid 4611686018427387901 (by decide)))
      (StreamId.ofParts .server .bidi 1152921504606846975)
  , checkEq "client-uni/index-max" (.ok (sid 4611686018427387902 (by decide)))
      (StreamId.ofParts .client .uni 1152921504606846975)
  , checkEq "server-uni/index-max" (.ok (sid 4611686018427387903 (by decide)))
      (StreamId.ofParts .server .uni 1152921504606846975)
  -- Index 2^60 and above does not fit in the 62-bit stream-ID space.
  , checkEq "client-bidi/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamId.ofParts .client .bidi 1152921504606846976)
  , checkEq "server-bidi/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamId.ofParts .server .bidi 1152921504606846976)
  , checkEq "client-uni/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamId.ofParts .client .uni 1152921504606846976)
  , checkEq "server-uni/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamId.ofParts .server .uni 1152921504606846976)
  -- Valid control beside the bound refusals.
  , checkEq "control/server-uni/index-max" (.ok (sid 4611686018427387903 (by decide)))
      (StreamId.ofParts .server .uni 1152921504606846975)
  ]

/-- Sequential allocation per class, advancing only `nextIndex`. -/
def allocationCases : List CheckCase :=
  [ checkEq "client-bidi/step-0" (allocation .client .bidi 0 2 0 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 0 2))
  , checkEq "client-bidi/step-1" (allocation .client .bidi 1 2 4 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 1 2))
  , checkEq "client-bidi/step-5" (allocation .client .bidi 5 10 20 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 5 10))
  , checkEq "server-bidi/step-0" (allocation .server .bidi 0 1 1 (by decide))
      (StreamIdSpace.allocate (space .server .bidi 0 1))
  , checkEq "client-uni/step-0" (allocation .client .uni 0 1 2 (by decide))
      (StreamIdSpace.allocate (space .client .uni 0 1))
  , checkEq "server-uni/step-0" (allocation .server .uni 0 1 3 (by decide))
      (StreamIdSpace.allocate (space .server .uni 0 1))
  , checkEq "server-uni/step-1" (allocation .server .uni 1 2 7 (by decide))
      (StreamIdSpace.allocate (space .server .uni 1 2))
  -- Valid controls in the same run as the limit refusals below.
  , checkEq "control/credit-available" (allocation .client .bidi 1 2 4 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 1 2))
  ]

/-- `MAX_STREAMS` refusal; the refused state remains at the same index for a later credit. -/
def limitCases : List CheckCase :=
  [ checkEq "at-limit/zero-credit-refused" (.error .streamLimitExceeded)
      (StreamIdSpace.allocate (space .client .bidi 0 0))
  , checkEq "at-limit/client-bidi-refused" (.error .streamLimitExceeded)
      (StreamIdSpace.allocate (space .client .bidi 2 2))
  , checkEq "above-limit/refused" (.error .streamLimitExceeded)
      (StreamIdSpace.allocate (space .server .uni 3 2))
  , checkEq "at-limit/repeated-refusal" (.error .streamLimitExceeded)
      (StreamIdSpace.allocate (space .client .bidi 2 2))
  -- Valid control: the same refused state with one more unit of credit still allocates index 2
  -- (value 8), proving the refusal did not consume the index.
  , checkEq "control/same-state-with-credit" (allocation .client .bidi 2 3 8 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 2 3))
  ]

/-- The index bound near `2^60`: allocation succeeds at `2^60 - 1` and refuses at `2^60`. -/
def boundCases : List CheckCase :=
  [ checkEq "client-bidi/max-index" (allocation .client .bidi 1152921504606846975 1152921504606846981
      4611686018427387900 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 1152921504606846975 1152921504606846981))
  , checkEq "server-uni/max-index" (allocation .server .uni 1152921504606846975 1152921504606846981
      4611686018427387903 (by decide))
      (StreamIdSpace.allocate (space .server .uni 1152921504606846975 1152921504606846981))
  -- Above the 62-bit value bound, even with generous MAX_STREAMS credit.
  , checkEq "client-bidi/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamIdSpace.allocate (space .client .bidi 1152921504606846976 1152921504606846981))
  , checkEq "server-uni/index-2^60-refused" (.error .streamIdBoundExceeded)
      (StreamIdSpace.allocate (space .server .uni 1152921504606846976 1152921504606846981))
  -- Valid control well below the bound.
  , checkEq "control/client-bidi" (allocation .client .bidi 0 2 0 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 0 2))
  ]

def groups : List CheckGroup :=
  [ { name := "streamid/classification", cases := classificationCases }
  , { name := "streamid/ofParts", cases := ofPartsCases }
  , { name := "streamid/allocation", cases := allocationCases }
  , { name := "streamid/limits", cases := limitCases }
  , { name := "streamid/bounds", cases := boundCases }
  ]

end StreamId
end Vectors
end QuicCheck
