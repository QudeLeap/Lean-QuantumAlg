/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-!
# Complete finite output of the first actual numerical division

The original digit and the two full payload words survive preparation.
The actual saved/reset/swap label updates only Y; the second real enable
toggle cancels the first one around that complete payload update. These
are finite label identities, with every pool, flag, address and suffix
retained. The disabled input does not require a nonzero denominator.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma first_digit_enabled_toggle (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    Control.digitEnabled capacity stream width bounded
        (Enable.step capacity stream width bounded state) =
      Control.digitEnabled capacity stream width bounded state := by
  unfold Control.digitEnabled
  simp only [Enable.step_digit]

private lemma first_prepared_payload_value (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (port : WordPort) (state : Raw capacity) :
    port.value (Control.prepareStep capacity stream width bounded state).1 =
      port.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := Control.prepare_other capacity stream width bounded
    ((resultWord (Nat.le_refl capacity) port).bit index)
    (Control.enable_payload_ne capacity positive port index)
    (Control.normal_payload_ne capacity port index) state
  change (port.bit capacity index).get
    (Control.prepareStep capacity stream width bounded state).1 =
      (port.bit capacity index).get state.1 at actual
  exact (WordPort.bit_get capacity port index _).symm.trans
    (actual.trans (WordPort.bit_get capacity port index _))

private lemma first_prepared_digit (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    Control.digitEnabled capacity stream width bounded
        (Control.prepareStep capacity stream width bounded state) =
      Control.digitEnabled capacity stream width bounded state := by
  change Control.digitEnabled capacity stream width bounded
    (Enable.step capacity stream width bounded (Control.copyStep capacity state)) = _
  rw [first_digit_enabled_toggle, Control.digitEnabled_copy]

/-- The real preparation supplies the original digit and the two complete original payloads. -/
lemma first_division_raw_value (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    firstDivisionRawWord params within stream width bounded state =
      if Control.digitEnabled capacity stream width bounded state then
        Call.Sparse.Division.quotient params within (Frame.work2 state.1)
          (Frame.numerator state.1)
      else Frame.numerator state.1 := by
  have x := first_prepared_payload_value capacity
    (Call.Phase.Enable.capacity_pos params within) stream width bounded .work2 state
  have y := first_prepared_payload_value capacity
    (Call.Phase.Enable.capacity_pos params within) stream width bounded .numerator state
  dsimp only [firstDivisionRawWord]
  rw [first_prepared_digit]
  change (if _ then Call.Sparse.Division.quotient params within
    (WordPort.work2.value _) (WordPort.numerator.value _) else WordPort.numerator.value _) = _
  rw [x, y]
  rfl

/-- The actual first enabled seed computes the independent original-digit quotient word. -/
lemma first_division_word_of_enabled_seed (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    firstDivisionRawWord params within stream width bounded
        (Enable.step capacity stream width bounded
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
            input numerator flags address)) =
      firstDivisionWord params within seedWithin stream width bounded
        input numerator flags address := by
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    input numerator flags address
  have x : Frame.work2 (Enable.step capacity stream width bounded initial).1 = input :=
    (enable_port_value capacity stream .work2 width bounded initial).trans
      (Inversion.Normal.Readout.seeded_work2 _ _ _ _ _ _)
  have y : Frame.numerator (Enable.step capacity stream width bounded initial).1 = numerator :=
    (enable_port_value capacity stream .numerator width bounded initial).trans
      (Inversion.Normal.Readout.seeded_numerator _ _ _ _ _ _)
  rw [first_division_raw_value, first_digit_enabled_toggle, x, y]
  rfl

private lemma first_numerator_payload_shape {capacity : Nat}
    (value : Fin (2 ^ capacity)) (state : Raw capacity) :
    (Inversion.Call.withNumerator state.1 value, state.2) =
      resultSetConstant (resultWord (Nat.le_refl capacity) .numerator) value state := by
  rw [Inversion.Normal.Readout.window_setWord .numerator, Inversion.Normal.Readout.setY_shape]

/-- The two actual enable toggles cancel around the complete numerical numerator update. -/
lemma division_cleared_full_setter
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) (cleanA : Frame.work1 state.1 = 0) :
    Enable.step capacity physical.stream physical.width physical.widthBound
        (Call.Sparse.Division.numericalLabel physical
          (Enable.step capacity physical.stream physical.width physical.widthBound state)) =
      (Inversion.Call.withNumerator state.1
        (firstDivisionRawWord params physical.within physical.stream physical.width
          physical.widthBound
          (Enable.step capacity physical.stream physical.width physical.widthBound state)),
        state.2) := by
  have cleanEnabled : Frame.work1
      (Enable.step capacity physical.stream physical.width physical.widthBound state).1 = 0 :=
    (enable_port_value capacity physical.stream .work1 physical.width
      physical.widthBound state).trans cleanA
  have toggled := Control.toggle_set_payload capacity
    (Call.Phase.Enable.capacity_pos params physical.within) .numerator
    physical.stream physical.width physical.widthBound
    (firstDivisionRawWord params physical.within physical.stream physical.width physical.widthBound
      (Enable.step capacity physical.stream physical.width physical.widthBound state))
    (Enable.step capacity physical.stream physical.width physical.widthBound state)
  dsimp only [Control.payload] at toggled
  rw [division_numerical_full_setter physical _ cleanEnabled, first_numerator_payload_shape,
    toggled, Enable.step_step]
  exact (first_numerator_payload_shape _ state).symm

/-- The real complete cleared label is the seeded label at its independent full quotient word. -/
lemma first_division_cleared_seeded_label
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    Enable.step capacity physical.stream physical.width physical.widthBound
        (Call.Sparse.Division.numericalLabel physical
          (Enable.step capacity physical.stream physical.width physical.widthBound
            (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
              input numerator flags address))) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input
        (firstDivisionWord params physical.within physical.inversionWithin physical.stream
          physical.width physical.widthBound input numerator flags address) flags address := by
  let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin input numerator flags address
  have cleanA : Frame.work1 initial.1 = 0 :=
    Inversion.Normal.Readout.seeded_work1_zero _ _ _ _ _ _
  have actual := division_cleared_full_setter physical initial cleanA
  have word := first_division_word_of_enabled_seed params physical.within
    physical.inversionWithin physical.stream physical.width physical.widthBound
    input numerator flags address
  rw [word] at actual
  refine actual.trans ?_
  exact (first_numerator_payload_shape _ initial).trans
    (Inversion.Normal.Readout.seeded_window_setNumerator _ _ _ _ _ _ _ (address, 0))

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
