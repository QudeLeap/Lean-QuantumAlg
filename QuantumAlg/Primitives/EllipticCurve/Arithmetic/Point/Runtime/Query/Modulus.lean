/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Construction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Modulus

/-!
# The complete quantum modulus through the actual query body

Both original arithmetic controls retain the full workspace modulus after
the native and stream placements. The actual whole-digit enable and its
literal inverse act only on the Window suffix. The complete label action
below includes arbitrary payloads, pads, history, controls and selector bits.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit

private def pointStep (w : Nat) (positive : 0 < w) (occurrence : Fin 6) :
    RuntimeWorkspace.Data w × Frame.Raw (w + 1) →
      RuntimeWorkspace.Data w × Frame.Raw (w + 1) :=
  if occurrence.val = 3 then
    RuntimeAddition.Exceptional.step w positive (Window.QueryColumns.assignment occurrence)
  else RuntimeAddition.step w (Window.QueryColumns.assignment occurrence)

private def placedPointStep (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (occurrence : Fin 6) : RuntimeBank.Prefix w → RuntimeBank.Prefix w :=
  (streamPlacement w stream).step ((RuntimeBank.nativeView w).step
    (fun pair => (pointStep w positive occurrence pair.1, pair.2)))

/-- The full label follows the actual enable, placed arithmetic, and inverse-enable sequence. -/
def runtimeQueryBodyStep (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  let before := (state.1, Window.Enable.step (w + 1) stream width bounded state.2)
  let middle := placedPointStep w positive stream occurrence before
  (middle.1, Window.Enable.step (w + 1) stream width bounded middle.2)

private lemma pointBody_realizes (w : Nat) (positive : 0 < w) (occurrence : Fin 6)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w (w + 1))
      ((backend w positive).pointBody occurrence) environment
      (pointStep w positive occurrence) := by
  unfold Window.QueryColumns.Backend.pointBody pointStep
  by_cases exceptional : occurrence.val = 3
  · simp only [exceptional, ite_true]
    exact RuntimeAddition.Exceptional.realizes w positive
      (Window.QueryColumns.assignment occurrence) environment
  · simp only [exceptional, ite_false]
    exact RuntimeAddition.realizes w (Window.QueryColumns.assignment occurrence) environment

private lemma placedPoint_realizes (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (occurrence : Fin 6) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w)
      (placePoint w stream ((backend w positive).pointBody occurrence)) environment
      (placedPointStep w positive stream occurrence) :=
  (streamPlacement w stream).place_realizes ((RuntimeBank.nativeView w).place_realizes
    (UnitaryCircuit.Realizes.onBinaryPrefix (right := RuntimeBank.suffixEncoding w)
      (pointBody_realizes w positive occurrence environment)))

/-- Every complete basis column has the exact phase of the existing three-stage query body. -/
lemma runtimeQueryBody_realizes (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w)
      (body w positive stream width bounded occurrence) environment
      (runtimeQueryBodyStep w positive stream width bounded occurrence) :=
  (UnitaryCircuit.Realizes.onBinarySuffix (left := RuntimeWorkspace.encoding w)
    (Window.Enable.program_realizes (w + 1) stream width bounded environment)).seq
    ((placedPoint_realizes w positive stream occurrence environment).seq
      (UnitaryCircuit.Realizes.onBinarySuffix (left := RuntimeWorkspace.encoding w)
        (Window.Enable.inverseProgram_realizes (w + 1) stream width bounded environment)))

private lemma placed_read_retained {Source Target Value : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (layout : FullPlacement source target) (action : Source → Source)
    (sourceRead : Source → Value) (targetRead : Target → Value)
    (reads : ∀ state, sourceRead (layout.grouping state) = targetRead state)
    (retained : ∀ state, sourceRead (action state) = sourceRead state) (state : Target) :
    targetRead (layout.step action state) = targetRead state := by
  calc
    _ = sourceRead (layout.grouping (layout.step action state)) := (reads _).symm
    _ = sourceRead (action (layout.grouping state)) :=
      congrArg sourceRead (layout.grouping.apply_symm_apply _)
    _ = sourceRead (layout.grouping state) := retained _
    _ = _ := reads state

private lemma pointStep_modulus (w : Nat) (positive : 0 < w) (occurrence : Fin 6)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (pointStep w positive occurrence state).1.1 = state.1.1 := by
  unfold pointStep
  split
  · exact RuntimeAddition.Exceptional.runtimeExceptionalAddition_step_modulus
      w positive (Window.QueryColumns.assignment occurrence) state
  · exact RuntimeAddition.runtimeAddition_step_modulus
      w (Window.QueryColumns.assignment occurrence) state

private lemma placedPointStep_modulus (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (occurrence : Fin 6) (state : RuntimeBank.Prefix w) :
    (placedPointStep w positive stream occurrence state).1.1 = state.1.1 := by
  have native : ∀ label : RuntimeBank.Prefix w,
      ((RuntimeBank.nativeView w).step
        (fun pair => (pointStep w positive occurrence pair.1, pair.2)) label).1.1 =
          label.1.1 := by
    intro label
    exact placed_read_retained (RuntimeBank.nativeView w) _
      (fun pair : (RuntimeWorkspace.Data w × Frame.Raw (w + 1)) ×
          (Window.Address × Window.Extra (w + 1)) => pair.1.1.1)
      (fun current : RuntimeBank.Prefix w => current.1.1)
      (fun current => congrArg
        (fun pair : (RuntimeWorkspace.Data w × Frame.Raw (w + 1)) ×
            (Window.Address × Window.Extra (w + 1)) => pair.1.1.1)
        (RuntimeBank.nativeView_grouping w current))
      (fun pair => pointStep_modulus w positive occurrence pair.1) label
  exact placed_read_retained (streamPlacement w stream) _
    (fun current : RuntimeBank.Prefix w => current.1.1)
    (fun current : RuntimeBank.Prefix w => current.1.1)
    (by
      intro current
      rw [streamPlacement_grouping]) native state

/-- The full w+1-bit modulus survives every actual query occurrence on arbitrary labels. -/
lemma runtimeQueryBodyStep_modulus (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (state : RuntimeBank.Prefix w) :
    (runtimeQueryBodyStep w positive stream width bounded occurrence state).1.1 = state.1.1 :=
  placedPointStep_modulus w positive stream occurrence
    (state.1, Window.Enable.step (w + 1) stream width bounded state.2)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
