import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.StreamId` and `Quic.StreamIdSpace`

Public-API contract scenarios for RFC 9000 §2.1 stream IDs: exact low-two-bit
classification and `ofParts` assembly for all four initiator/type classes, the
`2^60` index bound with valid maximum-index controls, sequential allocation per
class, and `MAX_STREAMS` exhaustion that refuses without consuming an index.
-/

namespace QuicCheck
namespace Contracts
namespace StreamId

open Quic
open QuicCheck

private def sid (value : Nat) (hv : value < 2 ^ 62) : StreamId := ⟨value, hv⟩

private def space (endpoint : Endpoint) (kind : StreamType) (nextIndex maxStreams : Nat) :
    StreamIdSpace :=
  { endpoint := endpoint, kind := kind, nextIndex := nextIndex, maxStreams := maxStreams }

private def okId (value : Nat) (hv : value < 2 ^ 62) : Except StreamError StreamId :=
  .ok (sid value hv)

private def okAlloc (endpoint : Endpoint) (kind : StreamType) (nextIndex maxStreams : Nat)
    (expectedValue : Nat) (hv : expectedValue < 2 ^ 62) :
    Except StreamError (StreamId × StreamIdSpace) :=
  .ok (sid expectedValue hv,
    { endpoint := endpoint, kind := kind, nextIndex := nextIndex + 1, maxStreams := maxStreams })

/-- Low-two-bit classification and `value / 4` index for `0..7` across the four classes. -/
def classificationCases : List CheckCase :=
  [ checkEq "client-bidi/0/class" (.client, .bidi)
      (StreamId.initiator (sid 0 (by decide)), StreamId.kind (sid 0 (by decide)))
  , checkEq "client-bidi/0/index" 0 (StreamId.index (sid 0 (by decide)))
  , checkEq "server-bidi/1/class" (.server, .bidi)
      (StreamId.initiator (sid 1 (by decide)), StreamId.kind (sid 1 (by decide)))
  , checkEq "server-bidi/1/index" 0 (StreamId.index (sid 1 (by decide)))
  , checkEq "client-uni/2/class" (.client, .uni)
      (StreamId.initiator (sid 2 (by decide)), StreamId.kind (sid 2 (by decide)))
  , checkEq "client-uni/2/index" 0 (StreamId.index (sid 2 (by decide)))
  , checkEq "server-uni/3/class" (.server, .uni)
      (StreamId.initiator (sid 3 (by decide)), StreamId.kind (sid 3 (by decide)))
  , checkEq "server-uni/3/index" 0 (StreamId.index (sid 3 (by decide)))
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
  -- Maximum index 2^60 - 1 in each class: index is value / 4 and class bits stay exact.
  , checkEq "max/client-bidi/class-index" (.client, .bidi, 1152921504606846975)
      (StreamId.initiator (sid 4611686018427387900 (by decide)),
        StreamId.kind (sid 4611686018427387900 (by decide)),
        StreamId.index (sid 4611686018427387900 (by decide)))
  , checkEq "max/server-bidi/class-index" (.server, .bidi, 1152921504606846975)
      (StreamId.initiator (sid 4611686018427387901 (by decide)),
        StreamId.kind (sid 4611686018427387901 (by decide)),
        StreamId.index (sid 4611686018427387901 (by decide)))
  , checkEq "max/client-uni/class-index" (.client, .uni, 1152921504606846975)
      (StreamId.initiator (sid 4611686018427387902 (by decide)),
        StreamId.kind (sid 4611686018427387902 (by decide)),
        StreamId.index (sid 4611686018427387902 (by decide)))
  , checkEq "max/server-uni/class-index" (.server, .uni, 1152921504606846975)
      (StreamId.initiator (sid 4611686018427387903 (by decide)),
        StreamId.kind (sid 4611686018427387903 (by decide)),
        StreamId.index (sid 4611686018427387903 (by decide)))
  ]

/-- `ofParts` assembly for all four classes, maximum valid index controls, and `2^60` refusals. -/
def ofPartsCases : List CheckCase :=
  [ checkEq "client-bidi/index-0" (okId 0 (by decide)) (StreamId.ofParts .client .bidi 0)
  , checkEq "server-bidi/index-0" (okId 1 (by decide)) (StreamId.ofParts .server .bidi 0)
  , checkEq "client-uni/index-0" (okId 2 (by decide)) (StreamId.ofParts .client .uni 0)
  , checkEq "server-uni/index-0" (okId 3 (by decide)) (StreamId.ofParts .server .uni 0)
  , checkEq "client-bidi/index-7" (okId 28 (by decide)) (StreamId.ofParts .client .bidi 7)
  , checkEq "server-bidi/index-7" (okId 29 (by decide)) (StreamId.ofParts .server .bidi 7)
  , checkEq "client-uni/index-7" (okId 30 (by decide)) (StreamId.ofParts .client .uni 7)
  , checkEq "server-uni/index-7" (okId 31 (by decide)) (StreamId.ofParts .server .uni 7)
  -- Maximum valid index 2^60 - 1 in every class is accepted with exact class bits.
  , checkEq "client-bidi/index-max" (okId 4611686018427387900 (by decide))
      (StreamId.ofParts .client .bidi 1152921504606846975)
  , checkEq "server-bidi/index-max" (okId 4611686018427387901 (by decide))
      (StreamId.ofParts .server .bidi 1152921504606846975)
  , checkEq "client-uni/index-max" (okId 4611686018427387902 (by decide))
      (StreamId.ofParts .client .uni 1152921504606846975)
  , checkEq "server-uni/index-max" (okId 4611686018427387903 (by decide))
      (StreamId.ofParts .server .uni 1152921504606846975)
  -- Index 2^60 and above leaves the 62-bit stream-ID space.
  , checkEq "client-bidi/index-2^60-refused" (.error .streamIdBoundExceeded : Except StreamError StreamId)
      (StreamId.ofParts .client .bidi 1152921504606846976)
  , checkEq "server-bidi/index-2^60-refused" (.error .streamIdBoundExceeded : Except StreamError StreamId)
      (StreamId.ofParts .server .bidi 1152921504606846976)
  , checkEq "client-uni/index-2^60-refused" (.error .streamIdBoundExceeded : Except StreamError StreamId)
      (StreamId.ofParts .client .uni 1152921504606846976)
  , checkEq "server-uni/index-2^60-refused" (.error .streamIdBoundExceeded : Except StreamError StreamId)
      (StreamId.ofParts .server .uni 1152921504606846976)
  , checkEq "client-bidi/index-above-2^60-refused"
      (.error .streamIdBoundExceeded : Except StreamError StreamId)
      (StreamId.ofParts .client .bidi 1152921504606846977)
  -- Valid maximum-index control beside the bound refusals in the same run.
  , checkEq "control/server-uni/index-max" (okId 4611686018427387903 (by decide))
      (StreamId.ofParts .server .uni 1152921504606846975)
  ]

/-- Two consecutive allocations from the returned state stay in class, increase, and advance
only `nextIndex`. -/
private def chainCases (label : String) (endpoint : Endpoint) (kind : StreamType)
    (expected0 expected1 : Nat) (hv0 : expected0 < 2 ^ 62) (hv1 : expected1 < 2 ^ 62) :
    List CheckCase :=
  let s0 : StreamIdSpace := space endpoint kind 0 2
  let s1Expected : StreamIdSpace := { s0 with nextIndex := 1 }
  let s2Expected : StreamIdSpace := { s0 with nextIndex := 2 }
  match StreamIdSpace.allocate s0 with
  | .error _ =>
    [ { label := s!"{label}/first-ok"
        passed := false
        detail := s!"expected ok, observed error" } ]
  | .ok (id0, s1) =>
    [ checkEq s!"{label}/first-id" (sid expected0 hv0) id0
    , checkEq s!"{label}/first-state" s1Expected s1
    , checkEq s!"{label}/first-class" (endpoint, kind)
        (StreamId.initiator id0, StreamId.kind id0)
    , checkEq s!"{label}/first-index" 0 (StreamId.index id0)
    ] ++
    match StreamIdSpace.allocate s1 with
    | .error _ =>
      [ { label := s!"{label}/second-ok"
          passed := false
          detail := s!"expected ok, observed error" } ]
    | .ok (id1, s2) =>
      [ checkEq s!"{label}/second-id" (sid expected1 hv1) id1
      , checkEq s!"{label}/second-state" s2Expected s2
      , checkEq s!"{label}/second-class" (endpoint, kind)
          (StreamId.initiator id1, StreamId.kind id1)
      , checkEq s!"{label}/second-index" 1 (StreamId.index id1)
      , checkBool s!"{label}/increasing-unique" (id0.value < id1.value && id0 != id1)
      ]

/-- Sequential allocation for all four classes, with exact IDs and state advancement. -/
def allocationCases : List CheckCase :=
  [ checkEq "client-bidi/step-0" (okAlloc .client .bidi 0 3 0 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 0 3))
  , checkEq "server-bidi/step-0" (okAlloc .server .bidi 0 3 1 (by decide))
      (StreamIdSpace.allocate (space .server .bidi 0 3))
  , checkEq "client-uni/step-0" (okAlloc .client .uni 0 3 2 (by decide))
      (StreamIdSpace.allocate (space .client .uni 0 3))
  , checkEq "server-uni/step-0" (okAlloc .server .uni 0 3 3 (by decide))
      (StreamIdSpace.allocate (space .server .uni 0 3))
  , checkEq "client-bidi/step-3" (okAlloc .client .bidi 3 10 12 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 3 10))
  , checkEq "server-bidi/step-3" (okAlloc .server .bidi 3 10 13 (by decide))
      (StreamIdSpace.allocate (space .server .bidi 3 10))
  , checkEq "client-uni/step-3" (okAlloc .client .uni 3 10 14 (by decide))
      (StreamIdSpace.allocate (space .client .uni 3 10))
  , checkEq "server-uni/step-3" (okAlloc .server .uni 3 10 15 (by decide))
      (StreamIdSpace.allocate (space .server .uni 3 10))
  ]
  ++ chainCases "client-bidi/chain" .client .bidi 0 4 (by decide) (by decide)
  ++ chainCases "server-bidi/chain" .server .bidi 1 5 (by decide) (by decide)
  ++ chainCases "client-uni/chain" .client .uni 2 6 (by decide) (by decide)
  ++ chainCases "server-uni/chain" .server .uni 3 7 (by decide) (by decide)

/-- `MAX_STREAMS` exhaustion refuses without consuming an index; added credit allocates the
same next index with the other space fields preserved. -/
def limitCases : List CheckCase :=
  [ checkEq "at-limit/zero-credit" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .bidi 0 0))
  , checkEq "at-limit/client-bidi" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .bidi 2 2))
  , checkEq "at-limit/server-bidi" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .server .bidi 1 1))
  , checkEq "at-limit/client-uni" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .uni 4 4))
  , checkEq "at-limit/server-uni" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .server .uni 3 3))
  , checkEq "above-limit/server-uni" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .server .uni 5 3))
  , checkEq "at-limit/repeated-refusal" (.error .streamLimitExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .bidi 2 2))
  -- Valid controls: the same refused states with one extra unit of credit allocate the next
  -- index, proving refusals did not consume an index.
  , checkEq "control/client-bidi-extra-credit" (okAlloc .client .bidi 2 3 8 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 2 3))
  , checkEq "control/server-bidi-extra-credit" (okAlloc .server .bidi 1 2 5 (by decide))
      (StreamIdSpace.allocate (space .server .bidi 1 2))
  , checkEq "control/client-uni-extra-credit" (okAlloc .client .uni 4 5 18 (by decide))
      (StreamIdSpace.allocate (space .client .uni 4 5))
  , checkEq "control/server-uni-extra-credit" (okAlloc .server .uni 3 4 15 (by decide))
      (StreamIdSpace.allocate (space .server .uni 3 4))
  ]

/-- The `2^60` index bound during allocation, with valid maximum-index controls. -/
def boundCases : List CheckCase :=
  [ checkEq "client-bidi/max-index" (okAlloc .client .bidi 1152921504606846975 1152921504606846977
      4611686018427387900 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 1152921504606846975 1152921504606846977))
  , checkEq "server-uni/max-index" (okAlloc .server .uni 1152921504606846975 1152921504606846977
      4611686018427387903 (by decide))
      (StreamIdSpace.allocate (space .server .uni 1152921504606846975 1152921504606846977))
  , checkEq "client-bidi/index-2^60-refused"
      (.error .streamIdBoundExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .bidi 1152921504606846976 1152921504606846977))
  , checkEq "server-uni/index-2^60-refused"
      (.error .streamIdBoundExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .server .uni 1152921504606846976 1152921504606846977))
  , checkEq "client-bidi/index-above-2^60-refused"
      (.error .streamIdBoundExceeded : Except StreamError (StreamId × StreamIdSpace))
      (StreamIdSpace.allocate (space .client .bidi 1152921504606846977 1152921504606846981))
  -- Valid control below the index bound in the same run.
  , checkEq "control/client-bidi" (okAlloc .client .bidi 0 2 0 (by decide))
      (StreamIdSpace.allocate (space .client .bidi 0 2))
  ]

def groups : List CheckGroup :=
  [ { name := "contract/streamid/classification", cases := classificationCases }
  , { name := "contract/streamid/ofparts", cases := ofPartsCases }
  , { name := "contract/streamid/allocation", cases := allocationCases }
  , { name := "contract/streamid/limits", cases := limitCases }
  , { name := "contract/streamid/bounds", cases := boundCases }
  ]

end StreamId
end Contracts
end QuicCheck
