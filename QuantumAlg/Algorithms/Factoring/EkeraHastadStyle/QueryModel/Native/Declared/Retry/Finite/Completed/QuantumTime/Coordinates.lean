/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Costs
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources


/-! # Zero-duration classical coordinates of declared batch transitions -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

private lemma quantumWeight_zero_of_classical_coordinates {execution : ExecutionModel}
    (pool : ResourcePool execution)
    (absent : ∀ event : Resource.Event execution,
      (∀ label, event ≠ .classicalOperation label) → ResourcePool.count event pool = 0) :
    ResourcePool.weightedCount Resource.Event.quantumDuration pool = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event emitted
  cases event with
  | classicalOperation _ => rfl
  | classicalQuery _ => rfl
  | preparation _ => rfl
  | measurement _ => rfl
  | gate coordinate =>
      have zero := absent (.gate coordinate) (fun _ => by simp)
      have positive := Multiset.count_pos.mpr emitted
      exact False.elim ((Nat.ne_of_gt positive) zero)
  | oracle coordinate =>
      have zero := absent (.oracle coordinate) (fun _ => by simp)
      have positive := Multiset.count_pos.mpr emitted
      exact False.elim ((Nat.ne_of_gt positive) zero)

private lemma source_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (Batch.sourceEventBudget N) = 0 :=
  quantumWeight_zero_of_classical_coordinates _
    (fun event outside => declared_source_count_eq_zero event outside N)

private lemma recovery_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (LatticeFixedBatchRecoveryMachine.eventEnvelope (model := model N) N) = 0 :=
  quantumWeight_zero_of_classical_coordinates _
    (fun event outside => declared_recovery_count_eq_zero event outside N)

private lemma selection_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (Retry.selectionEventBudget N) = 0 := by
  simp [Retry.selectionEventBudget, Optional.eventEnvelope,
    ClassicalRoutines.FirstAccepted.Direct.copyTrace, Resource.Event.quantumDuration]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
