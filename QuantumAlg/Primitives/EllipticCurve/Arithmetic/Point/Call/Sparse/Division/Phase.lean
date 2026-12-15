/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Restored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Recovered
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Util.NumberTheory.SharedEEA.InverseOutput.Roundtrip

/-! # The recovered and disabled labels yield the original full numerator character -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
noncomputable section

open EncodedBit.WindowLookup (resultSetConstant)

namespace OrdinaryInput

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  (data : OrdinaryInput params capacity)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (tail : Window.Address × Window.Extra capacity)

def phaseInput : Window.Raw capacity :=
  Window.Control.restoreStep capacity stream width bounded
    (Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      (quotient params data.within data.input data.numerator), tail)

lemma phaseInput_actual :
    phaseInput data stream width bounded tail =
      Window.Control.restoreStep capacity stream width bounded
        (Inversion.Call.withNumerator
          (Inversion.Call.withSavedWord (quotient params data.within data.input data.numerator)
            data.seed) 0, tail) := by
  unfold phaseInput
  rw [Inversion.Call.recoveredNormal_restoredSeed]
  rfl

lemma phaseInput_work1 :
    Frame.work1 (phaseInput data stream width bounded tail).1 =
      quotient params data.within data.input data.numerator :=
  (restore_word capacity data.capacity_pos stream width bounded _ .work1).trans
    (Inversion.Call.recoveredNormal_work1 (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      (quotient params data.within data.input data.numerator))

lemma phaseInput_work2 :
    Frame.work2 (phaseInput data stream width bounded tail).1 = data.input :=
  (restore_word capacity data.capacity_pos stream width bounded _ .work2).trans
    (Inversion.Call.recoveredNormal_work2 (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      (quotient params data.within data.input data.numerator))

lemma phaseInput_numerator :
    Frame.numerator (phaseInput data stream width bounded tail).1 = 0 :=
  (restore_word capacity data.capacity_pos stream width bounded _ .numerator).trans
    (Inversion.Call.recoveredNormal_numerator (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      (quotient params data.within data.input data.numerator))

lemma quotient_bound :
    (quotient params data.within data.input data.numerator).val <
      Arithmetic.Sparse.modulus params := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  exact ZMod.val_lt _

lemma quotient_recomputed :
    ((quotient params data.within data.input data.numerator).val * data.input.val) %
        Arithmetic.Sparse.modulus params = data.numerator.val := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  have inverse := congrArg Fin.val
    (NumberTheory.SharedEEA.CanonicalInverse.source_eq_word
      (Arithmetic.Sparse.modulus params) data.input.val data.coprime data.positive data.bounded)
  change (NumberTheory.SharedEEA.InverseOutput.word (Arithmetic.Sparse.modulus params)
    data.input.val data.positive data.bounded).val =
      ((data.input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val at inverse
  change (((data.numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
    (data.input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val * data.input.val) %
      Arithmetic.Sparse.modulus params = _
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt data.numeratorBound, ← inverse]
  exact (NumberTheory.SharedEEA.InverseOutput.recomputedValue_eq_iff
    (Arithmetic.Sparse.modulus params) data.input.val data.numerator.val
    data.coprime data.positive data.bounded).mpr data.numeratorBound

lemma phaseInput_source :
    (Phase.Sparse.source params (phaseInput data stream width bounded tail).1).val =
      data.input.val := by
  exact fieldValue_of_word params .work2 (phaseInput data stream width bounded tail).1 data.input
    (phaseInput_work2 data stream width bounded tail) data.bounded

lemma phaseInput_multiplier :
    (Phase.Sparse.multiplier params (phaseInput data stream width bounded tail).1).val =
      (quotient params data.within data.input data.numerator).val := by
  exact fieldValue_of_word params .work1 (phaseInput data stream width bounded tail).1 _
    (phaseInput_work1 data stream width bounded tail) data.quotient_bound

lemma phaseInput_product :
    Phase.Sparse.extendedProduct params data.within
      (phaseInput data stream width bounded tail).1 = data.numerator := by
  apply Fin.ext
  change ((Phase.Sparse.multiplier params (phaseInput data stream width bounded tail).1).val *
    (Phase.Sparse.source params (phaseInput data stream width bounded tail).1).val) %
      Arithmetic.Sparse.modulus params = _
  rw [phaseInput_multiplier, phaseInput_source]
  exact data.quotient_recomputed

lemma phaseInput_enabled
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    (Phase.Enable.flag capacity data.capacity_pos).get
      (phaseInput data stream width bounded tail).1 = true := by
  let recovered := Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
    (quotient params data.within data.input data.numerator)
  exact enabled_at_clean_address data stream width bounded tail recovered
    (Inversion.Call.recoveredNormal_address_zero (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.input data.numerator data.flags
      data.low_positive data.low_bounded (quotient params data.within data.input data.numerator))
    (Inversion.Call.recoveredNormal_flags (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      (quotient params data.within data.input data.numerator))
    selected

lemma phaseInput_character
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    Phase.Sparse.savedWord params data.within (Phase.Enable.flag capacity data.capacity_pos)
      (phaseInput data stream width bounded tail).1 = data.numerator := by
  rw [Phase.Sparse.savedWord, phaseInput_enabled data stream width bounded tail selected,
    ite_eq_left rfl]
  exact phaseInput_product data stream width bounded tail

lemma phaseInput_arithmetic :
    Phase.Sparse.FlagsClean (phaseInput data stream width bounded tail).1 := by
  intro index
  refine (restore_arithmetic capacity data.capacity_pos stream width bounded _ index).trans ?_
  rw [Inversion.Call.recoveredNormal_restoredSeed]
  exact saved_flags (quotient params data.within data.input data.numerator) data.seed
    (Inversion.Normal.Readout.seeded_arithmeticFlags (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags) index

end OrdinaryInput

namespace Inactive

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (state : Window.Raw capacity)

def phaseInput : Window.Raw capacity :=
  Window.Control.restoreStep capacity stream width bounded
    (Inversion.Call.withNumerator
      (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1) 0, state.2)

variable (enable : (Window.Enable.outputBit capacity).get state = false)
  (digit : Window.Control.digitEnabled capacity stream width bounded state = false)

include within enable digit in
lemma phaseInput_label : phaseInput stream width bounded state =
    (Inversion.Call.withNumerator
      (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1) 0, state.2) := by
  have saved : resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1)
      (Frame.numerator state.1) state =
      (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1, state.2) := by
    rw [Inversion.Normal.Readout.window_setWord]
    rfl
  have cleared : resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
      (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1, state.2) =
      (Inversion.Call.withNumerator
        (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1) 0, state.2) := by
    rw [Inversion.Normal.Readout.window_setWord, Inversion.Normal.Readout.setY_shape]
  unfold phaseInput
  rw [← cleared, ← saved,
    Window.Control.restore_set_payload capacity (Phase.Enable.capacity_pos params within),
    Window.Control.restore_set_payload capacity (Phase.Enable.capacity_pos params within),
    (control_steps stream width bounded state enable digit).2]

include within enable digit in
lemma phaseInput_enabled :
    (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params within)).get
    (phaseInput stream width bounded state).1 = false := by
  rw [phaseInput_label params within stream width bounded state enable digit]
  refine (saved_observed (Frame.numerator state.1) state.1
    (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params within))
    (fun port i => (Phase.Enable.word_ne capacity
      (Phase.Enable.capacity_pos params within) port i).symm)).trans ?_
  exact (congrArg (fun bit : EncodedBit (Window.encoding capacity) => bit.get state)
    (Phase.Enable.window_flag capacity (Phase.Enable.capacity_pos params within))).trans enable

include within enable digit in
lemma phaseInput_work1 : Frame.work1 (phaseInput stream width bounded state).1 =
    Frame.numerator state.1 := by
  rw [phaseInput_label params within stream width bounded state enable digit]
  exact Inversion.Call.withSavedWord_work1 (Frame.numerator state.1) state.1

include within enable digit in
lemma phaseInput_character : Phase.Sparse.savedWord params within
    (Phase.Enable.flag capacity (Phase.Enable.capacity_pos params within))
    (phaseInput stream width bounded state).1 = Frame.numerator state.1 := by
  rw [Phase.Sparse.savedWord,
    phaseInput_enabled params within stream width bounded state enable digit, ite_eq_right]
  · exact phaseInput_work1 params within stream width bounded state enable digit
  · decide

include within enable digit in
lemma phaseInput_arithmetic (flags : Phase.Sparse.FlagsClean state.1) :
    Phase.Sparse.FlagsClean (phaseInput stream width bounded state).1 := by
  rw [phaseInput_label params within stream width bounded state enable digit]
  exact saved_flags (Frame.numerator state.1) state.1 flags

end Inactive

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
