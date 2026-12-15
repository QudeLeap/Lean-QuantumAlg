/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Restored

/-!
# Actual sparse save, full reset and fresh backward source

The full reset Kraus column gives the same saved label with the numerator cleared.
Both branches use this post-measurement label directly in the fresh backward program.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section

open EncodedBit.WindowLookup (resultSetConstant)

namespace OrdinaryInput

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  (data : OrdinaryInput params capacity)

/-- This is the actual intrinsic normal output placed beside its original capacity complement. -/
def forward : Frame.Raw capacity :=
  Inversion.Normal.Readout.output (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin
    data.input data.numerator data.flags data.low_positive data.low_bounded

/-- The real control restoration preceding the E-selected sparse save. -/
def restored (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) : Window.Raw capacity :=
  Window.Control.restoreStep capacity stream width bounded (data.forward, tail)

/-- The actual same E-selected sparse save, retaining every suffix system. -/
def saved (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) : Window.Raw capacity :=
  let original := data.restored stream width bounded tail
  (Save.Sparse.Control.enableStep params data.within odd original.1, original.2)

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (tail : Window.Address × Window.Extra capacity)

private lemma restored_zero :
    Frame.work1 (data.restored stream width bounded tail).1 = 0 :=
  (restore_word capacity data.capacity_pos stream width bounded _ .work1).trans
    (Inversion.Normal.Readout.output_work1_zero (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.input data.numerator data.flags
      data.low_positive data.low_bounded data.low_coprime)

private lemma restored_flags :
    Save.Sparse.Selected.FlagsClean (data.restored stream width bounded tail).1 := by
  intro index
  refine (restore_arithmetic capacity data.capacity_pos stream width bounded
    (data.forward, tail) index).trans ?_
  have original := Inversion.Normal.Readout.output_arithmeticFlags
    (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin
    data.input data.numerator data.flags data.low_positive data.low_bounded
  fin_cases index
  · exact original.1
  · exact original.2.1
  · exact original.2.2

private lemma restored_inverse :
    (Save.Sparse.Selected.source params (data.restored stream width bounded tail).1).val =
      ((data.input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val := by
  have whole := restore_word capacity data.capacity_pos stream width bounded
    (data.forward, tail) .work2
  have field := congrArg (Frame.Field.lowWord (Arithmetic.Sparse.width params)) whole
  change Save.Sparse.Selected.source params (data.restored stream width bounded tail).1 =
    WordPort.work2.fieldValue (Arithmetic.Sparse.width params) data.forward at field
  rw [field]
  exact (Inversion.Normal.Readout.output_fieldValue (Arithmetic.Sparse.modulus params)
    capacity data.intrinsicWithin data.input data.numerator data.flags
    data.low_positive data.low_bounded (Arithmetic.Sparse.width params)
    (Nat.le_of_lt (Arithmetic.Sparse.modulus_lt_capacity params)) data.nontrivial
    data.low_coprime data.bounded).trans
    ((congrArg Fin.val (Inversion.Normal.Readout.output_work2
      (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin
      data.input data.numerator data.flags data.low_positive data.low_bounded data.bounded)).trans
      (inverse_value (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin data.input
        data.low_positive data.low_bounded data.low_coprime data.bounded))

private lemma restored_numerator :
    (Save.Sparse.Selected.multiplier params (data.restored stream width bounded tail).1).val =
      data.numerator.val := by
  have whole := (restore_word capacity data.capacity_pos stream width bounded
    (data.forward, tail) .numerator).trans
      (Inversion.Normal.Readout.output_numerator (Arithmetic.Sparse.modulus params)
        capacity data.intrinsicWithin data.input data.numerator data.flags
        data.low_positive data.low_bounded)
  exact fieldValue_of_word params .numerator (data.restored stream width bounded tail).1
    data.numerator whole data.numeratorBound

/-- The same native normal circuit produces the complete forward label from the real seed. -/
lemma forward_actual (normalSelected : data.flags.2.1 = true)
    (environment : OracleModel.empty.Interpretation) :
    (Window.suffixProgram capacity (Inversion.Normal.program (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.nontrivial)).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode (data.seed, tail)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode (data.forward, tail))) := by
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact Inversion.Normal.Readout.program_seeded_active (Arithmetic.Sparse.modulus params)
    capacity data.intrinsicWithin data.nontrivial environment data.input data.numerator data.flags
    data.low_coprime data.low_positive data.low_bounded normalSelected

private lemma restored_enabled
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    (Save.Inactive.Control.enable capacity data.capacity_pos).bit.get
      (data.restored stream width bounded tail).1 = true :=
  enabled_at_clean_address data stream width bounded tail data.forward
    (Inversion.Call.normal_output_address_zero (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.input data.numerator data.flags
      data.low_positive data.low_bounded)
    (Inversion.Normal.Readout.output_flags (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags
      data.low_positive data.low_bounded)
    selected

/-- Every bit of the actual saved Window is the original restored output with full A replaced. -/
lemma saved_label (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    data.saved odd stream width bounded tail =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1)
        (quotient params data.within data.input data.numerator)
        (data.restored stream width bounded tail) := by
  have point := save_quotient_label params data.within odd
    (Save.Inactive.Control.enable capacity data.capacity_pos)
    (Save.Sparse.Control.enable_outside params data.within data.capacity_pos)
    (data.restored stream width bounded tail).1
    (data.restored_zero stream width bounded tail)
    (data.restored_flags stream width bounded tail)
    (data.restored_enabled stream width bounded tail selected)
    data.input data.numerator (data.restored_inverse stream width bounded tail)
    (data.restored_numerator stream width bounded tail) data.numeratorBound
  change (Save.Sparse.Selected.step params data.within odd _ _
    (data.restored stream width bounded tail).1,
    (data.restored stream width bounded tail).2) = _
  rw [point, Inversion.Normal.Readout.window_setWord]
  rfl

/-- Actual control preparation cancels the real restoration around the same complete saved word. -/
lemma saved_prepared (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    Window.Control.prepareStep capacity stream width bounded
      (data.saved odd stream width bounded tail) =
      (Inversion.Call.savedNormal (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin
        data.input data.numerator data.flags data.low_positive data.low_bounded
        (quotient params data.within data.input data.numerator), tail) := by
  rw [data.saved_label stream width bounded tail odd selected]
  change Window.Control.prepareStep capacity stream width bounded
    (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1)
      (quotient params data.within data.input data.numerator)
      (Window.Control.restoreStep capacity stream width bounded (data.forward, tail))) = _
  rw [Window.Control.prepare_saved_restore capacity data.capacity_pos .work1,
    Inversion.Normal.Readout.window_setWord]
  rfl

variable (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (selected : Window.Control.digitEnabled capacity stream width bounded
    (data.seed, tail) = true)

include selected in
/-- The actual fresh inverse restores the full seed, with only same saved A and reset Y changed. -/
lemma resetPrepared_backward (normalSelected : data.flags.2.1 = true)
    (environment : OracleModel.empty.Interpretation) :
    (Window.suffixProgram capacity (Inversion.Reuse.backward (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.nontrivial)).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Control.prepareStep capacity stream width bounded
            (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
              (data.saved odd stream width bounded tail)))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Inversion.Call.withNumerator
            (Inversion.Call.withSavedWord (quotient params data.within data.input data.numerator)
              data.seed) 0, tail))) := by
  rw [Window.Control.prepare_set_payload capacity data.capacity_pos .numerator,
    data.saved_prepared stream width bounded tail odd selected,
    Inversion.Normal.Readout.window_setWord, Inversion.Normal.Readout.setY_shape]
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact (Inversion.Call.clearedNormal_backward (Arithmetic.Sparse.modulus params)
    capacity data.intrinsicWithin data.input data.numerator data.flags
    data.low_positive data.low_bounded (quotient params data.within data.input data.numerator)
    data.nontrivial data.low_coprime normalSelected environment).trans
    (congrArg
      (MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement.ket capacity)
      (Inversion.Call.recoveredNormal_restoredSeed (Arithmetic.Sparse.modulus params)
        capacity data.intrinsicWithin data.input data.numerator data.flags
        data.low_positive data.low_bounded (quotient params data.within data.input data.numerator)))

end OrdinaryInput

namespace Inactive

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (state : Window.Raw capacity)

/-- The actual disabled sparse save copies the complete original Y, including every high bit. -/
def saved : Window.Raw capacity :=
  (Save.Sparse.Control.enableStep params within odd state.1, state.2)

variable (cleanA : Frame.work1 state.1 = 0)
  (flags : Save.Sparse.Selected.FlagsClean state.1)
  (enable : (Window.Enable.outputBit capacity).get state = false)
  (digit : Window.Control.digitEnabled capacity stream width bounded state = false)

include cleanA flags enable in
/-- This complete label equality places no range or invertibility conditions on X or Y. -/
lemma saved_label : saved params within odd state =
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1)
      (Frame.numerator state.1) state := by
  have disabled : (Save.Inactive.Control.enable capacity
      (Phase.Enable.capacity_pos params within)).bit.get state.1 = false := by
    rw [← Phase.Enable.window_flag capacity (Phase.Enable.capacity_pos params within)] at enable
    exact enable
  have actual := save_inactive_label params within odd
    (Save.Inactive.Control.enable capacity (Phase.Enable.capacity_pos params within))
    (Save.Sparse.Control.enable_outside params within (Phase.Enable.capacity_pos params within))
    state.1 cleanA flags disabled
  change (Save.Sparse.Selected.step params within odd _ _ state.1, state.2) = _
  rw [actual, Inversion.Normal.Readout.window_setWord]
  rfl

include cleanA flags enable digit in
/-- The real disabled control transfer fixes the full copied label. -/
lemma saved_prepared : Window.Control.prepareStep capacity stream width bounded
    (saved params within odd state) =
      (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1, state.2) := by
  rw [saved_label params within odd state cleanA flags enable,
    Window.Control.prepare_set_payload capacity (Phase.Enable.capacity_pos params within) .work1,
    (control_steps stream width bounded state enable digit).1,
    Inversion.Normal.Readout.window_setWord]
  rfl

variable (nontrivial : 1 < Arithmetic.Sparse.modulus params)

include within in
private lemma intrinsicWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity :=
  (Nat.size_le.mpr (Arithmetic.Sparse.modulus_lt_capacity params)).trans within

variable
  (pool : Inversion.SelectedCleanPool (intrinsicWithin params within) state.1)
  (control : state.1.1.1.1.control = false)
  (normal : (Frame.normalBit capacity).get state.1 = false)

include pool control normal in
/-- The actual inactive normal circuit fixes arbitrary complete payload and capacity complement. -/
lemma forward_fixed (environment : OracleModel.empty.Interpretation) :
    (Window.suffixProgram capacity (Inversion.Normal.program (Arithmetic.Sparse.modulus params)
      capacity (intrinsicWithin params within) nontrivial)).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode state))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode state)) := by
  exact UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
    _ state.1 state.1 state.2
    (Inversion.Normal.program_apply_disabled (Arithmetic.Sparse.modulus params)
      capacity (intrinsicWithin params within) nontrivial environment state.1 pool control normal)

include cleanA flags enable digit pool control normal in
/-- Fresh backward fixes this exact inactive reset label for arbitrary original X and Y. -/
lemma resetPrepared_backward (environment : OracleModel.empty.Interpretation) :
    (Window.suffixProgram capacity (Inversion.Reuse.backward (Arithmetic.Sparse.modulus params)
      capacity (intrinsicWithin params within) nontrivial)).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Control.prepareStep capacity stream width bounded
            (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
              (saved params within odd state)))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Inversion.Call.withNumerator
            (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1) 0, state.2))) := by
  rw [Window.Control.prepare_set_payload capacity
      (Phase.Enable.capacity_pos params within) .numerator,
    saved_prepared params within odd stream width bounded state cleanA flags enable digit,
    Inversion.Normal.Readout.window_setWord, Inversion.Normal.Readout.setY_shape]
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  apply Inversion.Reuse.backward_apply_disabled (Arithmetic.Sparse.modulus params)
    capacity (intrinsicWithin params within) nontrivial environment
  · exact Inversion.Call.selectedCleanPool_withNumerator _ _ 0
      (Inversion.Call.withSavedWord_clean _ _ _ pool)
  · exact (saved_control (Frame.numerator state.1) state.1).trans control
  · change (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1).2.2.1 = false
    exact (congrArg (fun value : Frame.Controls => value.2.1)
      (Inversion.Call.withSavedWord_flags (Frame.numerator state.1) state.1)).trans normal

end Inactive

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
