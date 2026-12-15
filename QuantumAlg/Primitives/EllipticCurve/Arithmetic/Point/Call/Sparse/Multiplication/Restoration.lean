/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Restored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Initial

/-!
# Complete multiplication payload restoration under the original E envelope

The actual saved/reset swap restores all capacity A bits and changes only
the full original Y payload. The digit, address, selectors, complete seeded
history and every retained suffix remain those of the same input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit.WindowLookup (resultSetConstant)

private lemma window_saved {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) (tail : Window.Address × Window.Extra capacity) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1) value (state, tail) =
      (Inversion.Call.withSavedWord value state, tail) :=
  Inversion.Normal.Readout.window_setWord .work1 value state tail

private lemma window_numerator {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) (tail : Window.Address × Window.Extra capacity) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) value (state, tail) =
      (Inversion.Call.withNumerator state value, tail) := by
  rw [Inversion.Normal.Readout.window_setWord, Inversion.Normal.Readout.setY_shape]

private lemma enabled_work1 (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Window.Raw capacity) :
    Frame.work1 (Window.Enable.step capacity stream width bounded state).1 =
      Frame.work1 state.1 := by
  exact Window.Enable.step_word_of_disjoint capacity stream width bounded .work1
    (Phase.Enable.window_word_ne capacity positive .work1) state

private lemma toggle_word (capacity : Nat) (positive : 0 < capacity) (port : WordPort)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    Window.Enable.step capacity stream width bounded
        (resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value
        (Window.Enable.step capacity stream width bounded state) := by
  simpa only [Window.Control.payload] using
    Window.Control.toggle_set_payload capacity positive port stream width bounded value state

/-- Full saved/reset swap commutes with the literal live-E wrapper without dropping a system. -/
lemma sparse_multiplication_enabled_saved_reset_swap
    (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Frame.Raw capacity) (tail : Window.Address × Window.Extra capacity)
    (clean : Frame.work1 state = 0) (value : Fin (2 ^ capacity)) :
    Swap.windowStep capacity
        (Window.Enable.step capacity stream width bounded
          (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value state) 0, tail)) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) value
        (Window.Enable.step capacity stream width bounded (state, tail)) := by
  let enabled := Window.Enable.step capacity stream width bounded (state, tail)
  have cleanEnabled : Frame.work1 enabled.1 = 0 :=
    (enabled_work1 capacity positive stream width bounded (state, tail)).trans clean
  rw [← window_numerator, ← window_saved,
    toggle_word capacity positive .numerator,
    toggle_word capacity positive .work1]
  change Swap.windowStep capacity
    (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
      (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work1) value
        (enabled.1, enabled.2))) = _
  rw [window_saved, window_numerator, Swap.windowStep_eq,
    Swap.saved_reset_complete_label enabled.1 cleanEnabled value, window_numerator]

/-- Fresh backward, real E restoration and full swap return the original seed at the product. -/
lemma sparse_multiplication_recovered_result
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (data : Division.OrdinaryInput params capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) (value : Fin (2 ^ capacity)) :
    Swap.windowStep capacity
        (Window.Enable.step capacity stream width bounded
          (Inversion.Call.recoveredNormal (Arithmetic.Sparse.modulus params) capacity
            data.intrinsicWithin data.input data.numerator data.flags data.low_positive
            data.low_bounded value, tail)) =
      Window.Enable.step capacity stream width bounded
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          data.intrinsicWithin data.input value data.flags, tail) := by
  rw [Inversion.Call.recoveredNormal_restoredSeed]
  rw [sparse_multiplication_enabled_saved_reset_swap capacity data.capacity_pos stream width
    bounded _ tail
    (Inversion.Normal.Readout.seeded_work1_zero (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags) value]
  rw [← toggle_word capacity data.capacity_pos .numerator,
    Inversion.Normal.Readout.seeded_window_setNumerator]


/-- Full physical Y reset commutes with the original E toggle on every complete input label. -/
lemma sparse_multiplication_full_reset_label
    (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Frame.Raw capacity) (tail : Window.Address × Window.Extra capacity) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
        (Window.Enable.step capacity stream width bounded (state, tail)) =
      Window.Enable.step capacity stream width bounded
        (Inversion.Call.withNumerator state 0, tail) := by
  rw [← toggle_word capacity positive .numerator, window_numerator]

private lemma enabled_payload (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (port : WordPort) :
    port.value (Window.Enable.step capacity stream width bounded state).1 =
      port.value state.1 := by
  exact Window.Enable.step_word_of_disjoint capacity stream width bounded port
    (Phase.Enable.window_word_ne capacity positive port) state

/-- Saving A under the same E wrapper preserves every original Y bit at its complete capacity. -/
lemma sparse_multiplication_saved_seeded_numerator
    (modulus capacity : Nat) (within : modulus.size ≤ capacity) (positive : 0 < capacity)
    (input numerator value : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) :
    Frame.numerator
        (Window.Enable.step capacity stream width bounded
          (Inversion.Call.savedInitial modulus capacity within input numerator flags value,
            tail)).1 = numerator :=
  (enabled_payload capacity positive stream width bounded
    (Inversion.Call.savedInitial modulus capacity within input numerator flags value, tail)
    .numerator).trans
    ((Division.saved_numerator value
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags)).trans
      (Inversion.Normal.Readout.seeded_numerator modulus capacity within input numerator flags))

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
