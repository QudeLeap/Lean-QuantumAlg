/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Restoration

/-!
# Complete inactive multiplication labels with arbitrary binary payloads

Only the original physical scratch invariants are used. Full X and Y may
be arbitrary binary words. Save and complete Y reset retain the actual
selected EEA pool, internal control, independent N and all other systems;
the final real full-capacity swap returns the entire original label.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit.WindowLookup (resultSetConstant)

private lemma saved_reset_core (capacity : Nat)
    (state : Window.Raw capacity) (cleanA : Frame.work1 state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false) :
    let value := Frame.numerator state.1
    let cleared := resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
      (Inversion.Call.withSavedWord value state.1, state.2)
    Frame.numerator cleared.1 = 0 ∧ Phase.Sparse.FlagsClean cleared.1 ∧
      (Frame.normalBit capacity).get cleared.1 = false ∧
      Frame.work1 cleared.1 = value ∧ Swap.windowStep capacity cleared = state := by
  intro value cleared
  have shape : cleared =
      (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value state.1) 0, state.2) :=
    window_numerator 0 _ _
  have sameFlags : cleared.1.2 = state.1.2 := by
    rw [shape]
    exact Inversion.Call.withSavedWord_flags value state.1
  have afterFlags : Phase.Sparse.FlagsClean cleared.1 := by
    rw [shape]
    exact Division.saved_flags value state.1 flags
  have normal : (Frame.normalBit capacity).get cleared.1 = false :=
    (congrArg (fun controls : Frame.Controls => controls.2.1) sameFlags).trans disabled
  have saved : Frame.work1 cleared.1 = value := by
    rw [shape]
    exact Inversion.Call.withSavedWord_work1 value state.1
  have restored : Swap.windowStep capacity cleared = state := by
    rw [shape, Swap.windowStep_eq, Swap.saved_reset_complete_label state.1 cleanA value]
    rfl
  refine ⟨?_, afterFlags, normal, saved, restored⟩
  rw [shape]
  rfl

/-- All inactive forward/phase/backward premises follow from the same original physical input. -/
lemma sparse_multiplication_inactive_reset_properties
    (modulus capacity : Nat) (within : modulus.size ≤ capacity) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (cleanA : Frame.work1 state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false)
    (pool : Inversion.SelectedCleanPool within
      (Window.Enable.step capacity stream width bounded state).1)
    (control : (Window.Enable.step capacity stream width bounded state).1.1.1.1.control = false) :
    let value := Frame.numerator state.1
    let cleared := resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
      (Inversion.Call.withSavedWord value state.1, state.2)
    Frame.numerator cleared.1 = 0 ∧ Phase.Sparse.FlagsClean cleared.1 ∧
      (Frame.normalBit capacity).get cleared.1 = false ∧
      Inversion.SelectedCleanPool within
        (Window.Enable.step capacity stream width bounded cleared).1 ∧
      (Window.Enable.step capacity stream width bounded cleared).1.1.1.1.control = false ∧
      (Frame.normalBit capacity).get
        (Window.Enable.step capacity stream width bounded cleared).1 = false ∧
      Frame.work1 cleared.1 = value ∧ Swap.windowStep capacity cleared = state := by
  intro value cleared
  obtain ⟨zero, afterFlags, normal, saved, restored⟩ :=
    saved_reset_core capacity state cleanA flags disabled
  have before : Window.Enable.step capacity stream width bounded cleared =
      (Inversion.Call.withNumerator
        (Inversion.Call.withSavedWord value
          (Window.Enable.step capacity stream width bounded state).1) 0,
        (Window.Enable.step capacity stream width bounded state).2) := by
    change Window.Enable.step capacity stream width bounded
      (resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0
        (Inversion.Call.withSavedWord value state.1, state.2)) = _
    rw [← window_saved, toggle_word capacity positive .numerator,
      toggle_word capacity positive .work1, window_saved, window_numerator]
  have afterPool : Inversion.SelectedCleanPool within
      (Window.Enable.step capacity stream width bounded cleared).1 := by
    rw [before]
    exact Inversion.Call.selectedCleanPool_withNumerator within _ 0
      (Inversion.Call.withSavedWord_clean within value _ pool)
  have afterControl :
      (Window.Enable.step capacity stream width bounded cleared).1.1.1.1.control = false := by
    rw [before]
    exact (Division.saved_control value _).trans control
  have afterNormal : (Frame.normalBit capacity).get
      (Window.Enable.step capacity stream width bounded cleared).1 = false :=
    (enabled_normal capacity stream width bounded cleared).trans normal
  exact ⟨zero, afterFlags, normal, afterPool, afterControl, afterNormal, saved, restored⟩

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
