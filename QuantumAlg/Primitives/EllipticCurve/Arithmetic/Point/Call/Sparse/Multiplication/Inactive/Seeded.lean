/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Restoration

/-! # The actual native seed supplies every inactive full multiplication input invariant. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit EncodedBit.WindowLookup

/-- No field bound is needed for the complete false-N native seed and its live-E wrapper. -/
lemma sparse_multiplication_inactive_seeded_properties
    (modulus capacity : Nat) (within : modulus.size ≤ capacity) (positive : 0 < capacity)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool)
    (tail : Window.Address × Window.Extra capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    let state := Window.Enable.step capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (control, (false, work)), tail)
    Frame.work1 state.1 = 0 ∧ Phase.Sparse.FlagsClean state.1 ∧
      (Frame.normalBit capacity).get state.1 = false ∧
      Inversion.SelectedCleanPool within
        (Window.Enable.step capacity stream width bounded state).1 ∧
      (Window.Enable.step capacity stream width bounded state).1.1.1.1.control = false := by
  intro state
  let original := (Inversion.Normal.Readout.seeded modulus capacity within input numerator
    (control, (false, work)), tail)
  have cleanA : Frame.work1 state.1 = 0 :=
    (enabled_word capacity positive stream width bounded original .work1).trans
      (Inversion.Normal.Readout.seeded_work1_zero modulus capacity within input numerator
        (control, (false, work)))
  have flags : Phase.Sparse.FlagsClean state.1 := by
    intro index
    exact (enabled_arithmetic capacity positive stream width bounded original index).trans
      (Inversion.Normal.Readout.seeded_arithmeticFlags modulus capacity within input numerator
        (control, (false, work)) index)
  have normal : (Frame.normalBit capacity).get state.1 = false :=
    (enabled_normal capacity stream width bounded original).trans
      (congrArg (fun controls : Frame.Controls => controls.2.1)
        (Inversion.Normal.Readout.seeded_flags modulus capacity within input numerator
          (control, (false, work))))
  have returned : Window.Enable.step capacity stream width bounded state = original :=
    Window.Enable.step_step capacity stream width bounded original
  refine ⟨cleanA, flags, normal, ?_, ?_⟩
  · rw [returned]
    exact Inversion.Normal.Readout.seeded_selectedCleanPool modulus capacity within input numerator
      (control, (false, work))
  · rw [returned]
    exact Inversion.Normal.Readout.seeded_internalControl modulus capacity within input numerator
      (control, (false, work))

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
