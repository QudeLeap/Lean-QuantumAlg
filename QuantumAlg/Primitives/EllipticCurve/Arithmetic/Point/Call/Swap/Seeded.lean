/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Recovered
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Components.Encoded.BitGates.StateEquality

/-!
# Complete payload restoration and the saved/reset swap

These same-width label identities retain the entire physical frame.
The saved word may have arbitrary high bits. Every other bit, including
the original intrinsic seed, retained clock and Window suffix, is unchanged.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap

noncomputable section

open EncodedBit EncodedBit.WindowLookup

/-- The actual control restoration commutes with a complete numerical payload replacement. -/
lemma restore_complete_payload (capacity : Nat) (positive : 0 < capacity)
    (port : WordPort) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    Window.Control.restoreStep capacity stream width bounded
        (resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value
        (Window.Control.restoreStep capacity stream width bounded state) := by
  have actual := congrArg (Window.Control.restoreStep capacity stream width bounded)
    (Window.Control.prepare_saved_restore capacity positive port stream width bounded value state)
  rw [Window.Control.restore_prepare] at actual
  exact actual.symm

/-- The complete saved-A/reset-Y swap returns the original frame with precisely Y replaced. -/
lemma saved_reset_complete_label {capacity : Nat} (state : Frame.Raw capacity)
    (clean : Frame.work1 state = 0) (value : Fin (2 ^ capacity)) :
    step capacity (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value state) 0) =
      Inversion.Call.withNumerator state value := by
  apply state_eq_of_get_eq (Frame.encoding_surjective capacity)
  intro observed
  by_cases inA : ∃ index, (Frame.work1Bit capacity index).wire = observed.wire
  · obtain ⟨index, same⟩ := inA
    rw [← eq_of_wire_eq (Frame.work1Bit capacity index) observed same,
      Frame.work1Bit_get, step_work1, Frame.work1Bit_get]
    change (0 : Fin (2 ^ capacity)).val.testBit index.val =
      (Frame.work1 state).val.testBit index.val
    rw [clean]
  · have outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire :=
      fun index same => inA ⟨index, same⟩
    by_cases inY : ∃ index, (Frame.numeratorBit capacity index).wire = observed.wire
    · obtain ⟨index, same⟩ := inY
      rw [← eq_of_wire_eq (Frame.numeratorBit capacity index) observed same,
        Frame.numeratorBit_get, step_numerator, Frame.numeratorBit_get]
      change (Frame.work1 (Inversion.Call.withSavedWord value state)).val.testBit index.val = _
      rw [Inversion.Call.withSavedWord_work1]
      rfl
    · have outsideY : ∀ index, (Frame.numeratorBit capacity index).wire ≠ observed.wire :=
        fun index same => inY ⟨index, same⟩
      rw [step_other capacity _ observed outsideA outsideY,
        ← Inversion.Normal.Readout.setY_shape, ← Inversion.Normal.Readout.setY_shape]
      rw [resultSetConstant_observed
        (Inversion.Normal.Readout.payloadWord capacity .numerator) 0 observed outsideY,
        resultSetConstant_observed
          (Inversion.Normal.Readout.payloadWord capacity .numerator) value observed outsideY]
      exact resultSetConstant_observed
        (Inversion.Normal.Readout.payloadWord capacity .work1) value observed outsideA state

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
