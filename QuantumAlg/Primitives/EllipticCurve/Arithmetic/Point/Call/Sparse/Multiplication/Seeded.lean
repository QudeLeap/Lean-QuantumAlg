/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word

/-!
# Actual product save from the original complete seeded point input

Every arithmetic, selector and full-word source fact is derived from the
same original seed under the actual E toggle. The same prefix produces the
independent product beside that seed's full original history and Reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution (Store)
open EncodedBit.WindowLookup (encodedReferenceVector resultSetConstant)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

private lemma seeded_values (data : Division.OrdinaryInput params capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) :
    let state := Window.Enable.step capacity stream width bounded (data.seed, tail)
    Frame.work1 state.1 = 0 ∧ Save.Sparse.Selected.FlagsClean state.1 ∧
      (Frame.normalBit capacity).get state.1 = data.flags.2.1 ∧
      (Save.Sparse.Selected.source params state.1).val = data.input.val ∧
      (Save.Sparse.Selected.multiplier params state.1).val = data.numerator.val := by
  intro state
  have clean : Frame.work1 state.1 = 0 :=
    (Window.Enable.step_word_of_disjoint capacity stream width bounded .work1
      (Phase.Enable.window_word_ne capacity data.capacity_pos .work1)
      (data.seed, tail)).trans
      (Inversion.Normal.Readout.seeded_work1_zero (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags)
  have flags : Save.Sparse.Selected.FlagsClean state.1 := by
    intro index
    exact (enabled_arithmetic capacity data.capacity_pos stream width
      bounded (data.seed, tail) index).trans
      (Inversion.Normal.Readout.seeded_arithmeticFlags (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags index)
  have normal : (Frame.normalBit capacity).get state.1 = data.flags.2.1 :=
    (enabled_normal capacity stream width bounded (data.seed, tail)).trans
      (congrArg (fun controls : Frame.Controls => controls.2.1)
        (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
          data.intrinsicWithin data.input data.numerator data.flags))
  have fullX : WordPort.work2.value state.1 = data.input :=
    (Window.Enable.step_word_of_disjoint capacity stream width bounded .work2
      (Phase.Enable.window_word_ne capacity data.capacity_pos .work2)
      (data.seed, tail)).trans
      (Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags)
  have fullY : WordPort.numerator.value state.1 = data.numerator :=
    (Window.Enable.step_word_of_disjoint capacity stream width bounded .numerator
      (Phase.Enable.window_word_ne capacity data.capacity_pos .numerator)
      (data.seed, tail)).trans
      (Inversion.Normal.Readout.seeded_numerator (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags)
  exact ⟨clean, flags, normal,
    Division.fieldValue_of_word params .work2 state.1 data.input fullX data.bounded,
    Division.fieldValue_of_word params .numerator state.1 data.numerator fullY data.numeratorBound⟩

/-- The original same seeded X/Y and N internally supply the complete actual product save. -/
lemma sparse_multiplication_seeded_before_reference
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let value := product params data.within data.input data.numerator
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.beforeOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (data.seed, tail)) reference) =
      encodedReferenceVector (QubitLayout.canonical _) physical.sameWires
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
            data.intrinsicWithin data.input data.numerator data.flags value, tail)) reference := by
  intro value
  let state := Window.Enable.step capacity physical.stream physical.width physical.widthBound
    (data.seed, tail)
  obtain ⟨clean, flags, normal, source, multiplier⟩ :=
    seeded_values data physical.stream physical.width physical.widthBound tail
  have normalSelected : (physical.selector .multiplication).bit.get state.1 = true :=
    normal.trans selected
  have actual := sparse_multiplication_before_product_reference physical environment store state
    clean flags normalSelected data.input data.numerator source multiplier data.bounded reference
  have label : (Inversion.Call.withSavedWord value state.1, state.2) =
      Window.Enable.step capacity physical.stream physical.width physical.widthBound
        (Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
          data.intrinsicWithin data.input data.numerator data.flags value, tail) := by
    calc
      _ = resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1) value state :=
        (window_saved value state.1 state.2).symm
      _ = Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1) value
            (data.seed, tail)) :=
        (toggle_word capacity data.capacity_pos .work1 physical.stream physical.width
          physical.widthBound value (data.seed, tail)).symm
      _ = _ := by rw [window_saved]; rfl
  exact actual.trans (congrArg (fun raw : Window.Raw capacity =>
    encodedReferenceVector (QubitLayout.canonical _) physical.sameWires raw reference) label)

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
