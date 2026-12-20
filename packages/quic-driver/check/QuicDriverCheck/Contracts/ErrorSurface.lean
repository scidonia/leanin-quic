import QuicDriverCheck
import QuicDriver

/-!
# ST16 — DriverError new-constructor BEq/Repr breadth

Pure checks over the public `QuicDriver.DriverError` `Repr` and `BEq` instances: each new
nullary constructor renders as its exact identity-free stable text, is equal to itself, is
distinct from every other new constructor and from existing causes in both equality directions,
and existing causes keep their stable text and equality behavior.
-/

namespace QuicDriverCheck
namespace Contracts
namespace ErrorSurface

open QuicDriver
open QuicDriverCheck

private def newConstructors : List (String × DriverError) :=
  [ ("DriverError.cancelled", DriverError.cancelled),
    ("DriverError.deadline", DriverError.deadline),
    ("DriverError.idleTimeout", DriverError.idleTimeout),
    ("DriverError.admissionFull", DriverError.admissionFull),
    ("DriverError.sendBufferLimitExceeded", DriverError.sendBufferLimitExceeded),
    ("DriverError.wrongDirection", DriverError.wrongDirection) ]

private def reprCases : List CheckCase :=
  newConstructors.map fun (text, value) =>
    checkEq s!"ST16 reprStr of {text} is its exact identity-free stable text" text (reprStr value)

private def reflexiveCases : List CheckCase :=
  newConstructors.map fun (text, value) =>
    checkBool s!"ST16 {text} is equal to itself" (value == value)

private def distinctCases : List CheckCase :=
  newConstructors.flatMap fun (textA, a) =>
    newConstructors.flatMap fun (textB, b) =>
      if textA == textB then
        []
      else
        [ checkBool s!"ST16 {textA} == {textB} is false" (!(a == b)),
          checkBool s!"ST16 {textB} == {textA} is false" (!(b == a)),
          checkBool s!"ST16 BEq directions for {textA} and {textB} agree"
            ((a == b) == (b == a)) ]

private def existingCauses : List (String × DriverError) :=
  [ ("DriverError.handleClosed", DriverError.handleClosed),
    ("DriverError.engine ConnectionError.connectionClosed", DriverError.engine .connectionClosed) ]

private def existingCauseDistinctCases : List CheckCase :=
  newConstructors.flatMap fun (textA, a) =>
    existingCauses.flatMap fun (textB, b) =>
      [ checkBool s!"ST16 {textA} == {textB} is false" (!(a == b)),
        checkBool s!"ST16 {textB} == {textA} is false" (!(b == a)),
        checkBool s!"ST16 BEq directions for {textA} and {textB} agree"
          ((a == b) == (b == a)) ]

private def existingControlCases : List CheckCase :=
  [ checkEq "ST16 existing DriverError.handleClosed reprStr is unchanged"
      "DriverError.handleClosed" (reprStr (DriverError.handleClosed : DriverError)),
    checkEq "ST16 existing DriverError.streamClosed reprStr is unchanged"
      "DriverError.streamClosed" (reprStr (DriverError.streamClosed : DriverError)),
    checkEq "ST16 existing DriverError.wrongLane reprStr is unchanged"
      "DriverError.wrongLane" (reprStr (DriverError.wrongLane : DriverError)),
    checkBool "ST16 existing DriverError.handleClosed is equal to itself"
      ((DriverError.handleClosed : DriverError) == DriverError.handleClosed),
    checkBool "ST16 existing DriverError.handleClosed and streamClosed are distinct"
      (!((DriverError.handleClosed : DriverError) == DriverError.streamClosed)),
    checkBool "ST16 existing DriverError.engine connectionClosed is equal to itself"
      ((DriverError.engine .connectionClosed : DriverError) ==
        DriverError.engine .connectionClosed),
    checkBool "ST16 existing DriverError.engine connectionClosed is distinct from handleClosed"
      (!((DriverError.engine .connectionClosed : DriverError) == DriverError.handleClosed)) ]

def group : CheckGroup :=
  { name := "contract/drv-st-errors1"
    cases := reprCases ++ reflexiveCases ++ distinctCases ++ existingCauseDistinctCases ++
      existingControlCases }

end ErrorSurface
end Contracts
end QuicDriverCheck
