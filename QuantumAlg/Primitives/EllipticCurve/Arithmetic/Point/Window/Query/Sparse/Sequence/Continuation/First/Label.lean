/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-!
# The original numerical division label changes only its complete numerator

The actual prepare and restore steps cancel around the saved full word.
The existing complete saved/reset swap then restores A and every other
physical coordinate. The word is a genuine finite calculation; no quantum
state, circuit action or execution certificate is a premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- This is exactly the complete finite word in the original numerical division definition. -/
def firstDivisionRawWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    Fin (2 ^ capacity) :=
  let prepared := Control.prepareStep capacity stream width bounded state
  if Control.digitEnabled capacity stream width bounded prepared then
    Call.Sparse.Division.quotient params within (Frame.work2 prepared.1)
      (Frame.numerator prepared.1)
  else Frame.numerator prepared.1

private lemma restore_saved_swap (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Raw capacity) (cleanA : Frame.work1 state.1 = 0) :
    let prepared := Control.prepareStep capacity stream width bounded state
    Call.Swap.windowStep capacity
        (Control.restoreStep capacity stream width bounded
          (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value prepared.1) 0,
            prepared.2)) =
      (Inversion.Call.withNumerator state.1 value, state.2) := by
  intro prepared
  have shape (point : Frame.Raw capacity) (tail : Address × Extra capacity) :
      (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value point) 0, tail) =
        resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) 0
          (resultSetConstant (resultWord (Nat.le_refl capacity) .work1) value
            (point, tail)) := by
    rw [Inversion.Normal.Readout.window_setWord .work1,
      Inversion.Normal.Readout.window_setWord .numerator, Inversion.Normal.Readout.setY_shape]
    rfl
  rw [shape, Control.restore_set_payload capacity positive .numerator,
    Control.restore_set_payload capacity positive .work1]
  change Call.Swap.windowStep capacity
    (resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) 0
      (resultSetConstant (resultWord (Nat.le_refl capacity) .work1) value
        (Control.restoreStep capacity stream width bounded
          (Control.prepareStep capacity stream width bounded state)))) = _
  rw [Control.restore_prepare, Inversion.Normal.Readout.window_setWord .work1,
    Inversion.Normal.Readout.window_setWord .numerator,
    Inversion.Normal.Readout.setY_shape, Call.Swap.windowStep_eq]
  change (Call.Swap.step capacity
    (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value state.1) 0), state.2) = _
  exact congrArg (fun point => (point, state.2))
    (Call.Swap.saved_reset_complete_label state.1 cleanA value)

/-- The exact original full numerical division target preserves all but its complete Y word. -/
lemma division_numerical_full_setter
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) (cleanA : Frame.work1 state.1 = 0) :
    Call.Sparse.Division.numericalLabel physical state =
      (Inversion.Call.withNumerator state.1
        (firstDivisionRawWord params physical.within physical.stream physical.width
          physical.widthBound state), state.2) := by
  exact restore_saved_swap capacity (Call.Phase.Enable.capacity_pos params physical.within)
    physical.stream physical.width physical.widthBound
    (firstDivisionRawWord params physical.within physical.stream physical.width
      physical.widthBound state) state cleanA

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
