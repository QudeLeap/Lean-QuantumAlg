/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Events
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Zero quantum duration from the stronger native event ledger -/

namespace QuantumAlg.ResourcePool

/-- An empty native event ledger also rules out positive quantum duration. -/
private lemma zero_duration_of_native_zero {model : ExecutionModel} (pool : ResourcePool model)
    (empty : weightedCount Circuit.quantumLedgerWeight pool = 0) :
    weightedCount Resource.Event.quantumDuration pool = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Nat.le_trans ?_ (Nat.le_of_eq empty)
  exact Multiset.sum_map_le_sum_map Resource.Event.quantumDuration
    Circuit.quantumLedgerWeight (s := pool) (fun e _ => by
      cases e <;> simp [Resource.Event.quantumDuration, Circuit.quantumLedgerWeight,
        Circuit.keepQuantumEvent])

end QuantumAlg.ResourcePool

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines ClassicalRoutines.Modular.NativePower

noncomputable section

private abbrev quantumWeight {model : ExecutionModel} : ResourcePool model → Nat :=
  ResourcePool.weightedCount Resource.Event.quantumDuration

variable {model : ExecutionModel} [BitWord.Selected model]

/-- Every fixed native runtime-power instruction is a classical operation. -/
lemma nativePowerRuntime_quantumWeight_zero (width exponentWidth : Nat) :
    quantumWeight (Runtime.eventEnvelope model width exponentWidth) = 0 :=
  ResourcePool.zero_duration_of_native_zero _ (nativePowerRuntime_nativeWeight_zero _ _)

/-- Paid resize and modular powers preserve the zero native quantum duration of recovery. -/
lemma runtimeEventEnvelope_quantumWeight_zero (N sourceWidth additionalMembers : Nat) :
    quantumWeight (runtimeEventEnvelope (model := model) N sourceWidth additionalMembers) =
      0 :=
  ResourcePool.zero_duration_of_native_zero _ (runtimeEventEnvelope_nativeWeight_zero _ _ _)

/-- The actual stored-modulus recovery adds no quantum time on any syntactic path. -/
lemma runtimeInto_quantumTime_zero {ctx : RuntimeCtx model.kind}
    {N sourceWidth additionalMembers : Nat} (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).quantumTime path =
      0 := by
  apply Nat.eq_zero_of_le_zero
  exact (Circuit.depth_le_weightedCount_of_pool_le
    (runtimeInto (model := model) ctx input modulus parameter terminals result)
    Resource.Event.quantumDuration (runtimeEventEnvelope N sourceWidth additionalMembers)
    path (runtimeInto_pool_le input modulus parameter terminals result path)).trans_eq
      (runtimeEventEnvelope_quantumWeight_zero N sourceWidth additionalMembers)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
