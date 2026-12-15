/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Target

/-! # Exact fast reflection on every reachable input, with arbitrary retained suffixes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse

noncomputable section

open EncodedBit WindowLookup Native.SparseReflection.Fast

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

private lemma enabled_reflection {w : Nat} (c x : Fin (2 ^ w)) {a b : Bool}
    (canonical : x.val < c.val) (same : a = b) :
    (if a then MAU.Addition.TTK.Reflection.reflected c x else x).val =
      if b then c.val - 1 - x.val else x.val := by
  subst b
  cases a with
  | false => rfl
  | true => exact MAU.Addition.TTK.Reflection.reflected_value c x canonical

private lemma fast_word (state : Raw capacity)
    (canonical : (Frame.work2 state.1).val < Arithmetic.Sparse.modulus params) :
    reflectedWord capacity (Call.Phase.Enable.capacity_pos params within)
      (fastConstant params within) state.1 = Frame.work2 (step params within state).1 := by
  have same :
      (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get state.1 =
        (Enable.outputBit capacity).get state :=
    congrArg (fun bit : EncodedBit (encoding capacity) => bit.get state)
      (Call.Phase.Enable.window_flag capacity (Call.Phase.Enable.capacity_pos params within))
  apply Fin.ext
  exact (enabled_reflection (fastConstant params within) (Frame.work2 state.1)
    canonical same).trans (step_target_value params within state canonical).symm

/-- The fast circuit restores Work1 and implements the complete existing window action. -/
lemma fastProgram_ket (environment : OracleModel.empty.Interpretation) (state : Raw capacity)
    (clean : Frame.work1 state.1 = 0)
    (canonical : (Frame.work2 state.1).val < Arithmetic.Sparse.modulus params) :
    (fastProgram params within).applyNormalized environment (Call.Phase.Window.ket state) =
      Call.Phase.Window.ket (step params within state) := by
  have core := program_apply_clean capacity (Call.Phase.Enable.capacity_pos params within)
    (fastConstant params within) environment state.1 clean
  rw [fast_word params within state canonical] at core
  have restored := step_full_setter params within state
  rw [Inversion.Normal.Readout.window_setWord] at restored
  have actual := UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (environment := environment) (Frame.encoding capacity)
    (Call.Phase.Window.suffixEncoding capacity) (fastPointProgram params within) state.1
    (resultSetConstant (Call.Phase.Sparse.word capacity .work2)
      (Frame.work2 (step params within state).1) state.1) state.2 core
  exact actual.trans (congrArg Call.Phase.Window.ket restored.symm)

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
