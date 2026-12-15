/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Size
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Exact size of checking the recovered scalar against the supplied curve and points -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity : Nat}

private lemma compare_stage_static_size
    (left right : CInputRef ctx (PointShape width))
    (scratch : PointEquality.Native.Scratch ctx width) (output : CWriteRef ctx .bit)
    (stage : Fin 8) :
    (PointEquality.Native.stage (model := model) left right scratch output stage).size = 1 := by
  fin_cases stage <;> simp only [PointEquality.Native.stage, BitWord.instruction] <;> rfl

private lemma compare_static_size (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx .bit) :
    (PointEquality.Native.compareInto (model := model) left right output).size = 22 := by
  unfold PointEquality.Native.compareInto
  refine (withCells_size ctx (PointEquality.Native.scratchShapes width) _ 17 ?_).trans ?_
  · intro inner cells distinct transport separated
    simp only [PointEquality.Native.core, Circuit.forRange_size, compare_stage_static_size,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_one]
  · rfl

private lemma stored_verification_static_size
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) :
    (recoverAndVerifyStored (model := model) input sample inverseSuccess candidate reconstruction
      scalarResult accepted).size = 1214 * (capacity + 4) + 256 := by
  simp only [recoverAndVerifyStored, verifyStoredInto, storedVerificationTail,
    Circuit.circuit_seq_size, FiniteCyclicDLP.RawRecovery.Nearest.stored_nearest_static_size,
    ScalarMul.Native.Runtime.Input.into_size, compare_static_size, BitWord.instruction,
    Circuit.circuit_classical_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
