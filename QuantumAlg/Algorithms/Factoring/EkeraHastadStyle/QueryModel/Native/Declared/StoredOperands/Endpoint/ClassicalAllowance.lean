/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Classical.Allowance
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Util.RSA.ShortLog.Widths.SameBit
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import all QuantumAlg.Core.Base.Accounting.Weighted

/-! # The original same-bit classical caps for the actual borrowed-modulus endpoint -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines LatticeRecoveryResources

noncomputable section

private abbrev classicalWeight {model : ExecutionModel} : ResourcePool model → Nat :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight

private lemma word_classicalWeight {gates : GateModel} {oracles : OracleModel}
    {width : Nat} {layout : QuantumLayout width}
    (word : UnitaryCircuit gates oracles layout)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (word.eventCost operations services) = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event emitted
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        word operations services (.classicalOperation coordinate)
      have positive := Multiset.count_pos.mpr emitted
      change 0 < ResourcePool.count (.classicalOperation coordinate)
        (word.eventCost operations services) at positive
      rw [absent] at positive
      exact False.elim (Nat.not_lt_zero _ positive)
  | _ => rfl

private lemma member_classicalWeight (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight (memberEventBudget N) =
      1 := by
  simp [memberEventBudget, word_classicalWeight, Resource.Event.classicalOperationWeight]

private lemma reset_classicalWeight (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (resetEventBudget N) = 0 := by
  simp [resetEventBudget, ZReset.Bank.envelope, ZReset.eventEnvelope,
    Resource.Event.classicalOperationWeight]

private lemma selection_classicalWeight (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (Retry.selectionEventBudget N) = 3 := by
  simp [Retry.selectionEventBudget, FirstAccepted.Direct.Optional.eventEnvelope,
    ClassicalRoutines.FirstAccepted.Direct.copyTrace, Resource.Event.classicalOperationWeight]

private lemma sampler_classicalWeight_le (N : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (ShorStyle.Canonical.Sampler.Retained.nativeEnvelope (model N) N) ≤
      44 * modulusBits N + 163 := by
  have weighted := Multiset.sum_map_le_sum_map Resource.Event.classicalOperationWeight
    (fun _ : Resource.Event (model N) => 1)
    (s := ShorStyle.Canonical.Sampler.Retained.nativeEnvelope (model N) N)
    (fun event _ => by cases event <;> simp [Resource.Event.classicalOperationWeight])
  simpa only [ResourcePool.weightedCount, Multiset.map_const',
    Multiset.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one,
    ShorStyle.Canonical.Sampler.Retained.samplerRetainedEnvelope_card, modulusBits] using weighted

private lemma recovery_affine (modulusWidth m ell coordinateWidth : Nat) :
    LatticeFixedBatchRecoveryMachine.eventCountBound modulusWidth m ell coordinateWidth =
      97_125_852 * modulusWidth + 3_183_480 * m + 3_183_840 * ell +
        291_374_880 * coordinateWidth + 8_695_564_699 := by
  have choosePairs : Nat.choose 16 2 = 120 := by decide
  norm_num [LatticeFixedBatchRecoveryMachine.eventCountBound,
    LatticeFixedBatchRecoveryMachine.nearestPlaneEnvelopeBound, RSA.shortLogRecoveryFuel,
    modularSetupCardBound, candidateScanCardBound, candidateScanWork, candidateSlotCardBound,
    quadraticGuardedCardBound, natSqrtCardBound, QuadraticPrefix.discriminantWidth,
    QuadraticPrefix.centerWidth, choosePairs]
  omega

private lemma draw_overhead (N : Nat) :
    classicalWeight (drawPool N) ≤
      classicalWeight (ShorStyle.Canonical.Sampler.Retained.nativeEnvelope (model N) N) + 1 := by
  simp only [drawPool, StoredSource.drawEventBudget, StoredSource.remainingEvents,
    StoredSource.loaderEvent,
    ShorStyle.Canonical.Sampler.Retained.nativeEnvelope,
    ShorStyle.Canonical.Sampler.Program.nativeEnvelope, StoredTarget.targetModel, paidOracle,
    model, modulusBits, residueProposalCount, residueSamplingBits, classicalWeight,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_singleton,
    Resource.Event.classicalOperationWeight, Nat.mul_one]
  omega

private lemma setup_cost (N : Nat) :
    classicalWeight (setupEventBudget N) = 8 + 6 * (arithmeticBits N + 1) := by
  unfold setupEventBudget
  simp only [ResourcePool.weightedCount_add, LatticeFixedBatchRecoveryMachine.runtimePower_weight,
    classicalWeight, setupPrefixEvents, ResourcePool.weightedCount_ofList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Resource.Event.classicalOperationWeight]
  omega

private abbrev paidBatchClassicalBound (N : Nat) : Nat :=
  classicalWeight (drawPool N) + classicalWeight (recoveryEventBudget N) +
    36 + 16 * classicalWeight (setupEventBudget N)

private lemma firstCompleted_weight (N : Nat) :
    classicalWeight (firstCompletedPool N) = paidBatchClassicalBound N := by
  simp only [firstCompletedPool, initialBatchEventBudget, roundTailPool, initialSamplingEventBudget,
    copiedObservationPool, copiedReusePool, paidBatchClassicalBound, classicalWeight,
    ResourcePool.scale, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    member_classicalWeight, reset_classicalWeight, selection_classicalWeight]
  simp only [preparationEventBudget, Batch.copyEvent, Retry.packEvent,
    ResourcePool.weightedCount_singleton, ResourcePool.weightedCount_nsmul,
    Resource.Event.classicalOperationWeight]
  omega

private lemma nextCompleted_weight (N : Nat) :
    classicalWeight (nextCompletedPool N) = paidBatchClassicalBound N := by
  simp only [nextCompletedPool, reusedBatchEventBudget, roundTailPool, laterSamplingEventBudget,
    copiedReusePool, paidBatchClassicalBound, classicalWeight, ResourcePool.scale,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul, member_classicalWeight,
    reset_classicalWeight, selection_classicalWeight]
  simp only [Batch.copyEvent, Retry.packEvent, ResourcePool.weightedCount_singleton,
    Resource.Event.classicalOperationWeight]
  omega

private lemma completedBudget_weight (N count : Nat) :
    classicalWeight (completedEventBudget N count) = count * paidBatchClassicalBound N := by
  cases count with
  | zero => simp [completedEventBudget, classicalWeight]
  | succ count =>
      simp only [completedEventBudget, classicalWeight, ResourcePool.scale,
        ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
        firstCompleted_weight, nextCompleted_weight]
      rw [Nat.succ_mul, Nat.add_comm]

private lemma paidBatch_overhead (N : Nat) :
    paidBatchClassicalBound N ≤
      (44 * modulusBits N + 199 + LatticeFixedBatchRecoveryMachine.eventCountBound
        (modulusBits N) (shortLogBits N) (tradeoffBits N)
        (RSA.ShortLogWidths.coordinateWidth N (shortLogBits N) (tradeoffBits N))) +
      (194250001 + 16 * (8 + 6 * (arithmeticBits N + 1))) := by
  have draw := draw_overhead N
  have recovery := LatticeFixedBatchRecoveryMachine.runtimeRecovery_classical_overhead
    (model := model N) N (arithmeticBits N + 1)
  have sampler := sampler_classicalWeight_le N
  have baseline := LatticeFixedBatchRecoveryMachine.eventEnvelope_classicalWeight_le
    (model := model N) N
  unfold LatticePairCandidateRecovery.Width LatticeWideLllMachine.Width at baseline
  change classicalWeight (ShorStyle.Canonical.Sampler.Retained.nativeEnvelope (model N) N) ≤
    _ at sampler
  change classicalWeight (LatticeFixedBatchRecoveryMachine.eventEnvelope (model := model N) N)
    ≤ _ at baseline
  change classicalWeight (recoveryEventBudget N) ≤
    classicalWeight (LatticeFixedBatchRecoveryMachine.eventEnvelope (model := model N) N) +
      194250000 at recovery
  unfold paidBatchClassicalBound
  rw [setup_cost]
  omega

private lemma paidBatch_sameBit_le_linear {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (positive : 1 ≤ n) : paidBatchClassicalBound pair.modulus ≤ 2 ^ 52 * n + 1 := by
  have overhead := paidBatch_overhead pair.modulus
  rw [arithmeticBits_sameBit pair positive, modulusBits_sameBit pair positive,
    shortLogBits_sameBit pair positive, tradeoffBits_sameBit pair positive,
    RSA.ShortLogWidths.coordinateWidth_sameBit_parameters pair positive, recovery_affine]
    at overhead
  have tradeoff : (n + 2) / 2 ≤ n := by omega
  simp only [RSA.GeneratorOrder.m, RSA.GeneratorOrder.ell] at overhead
  norm_num at overhead ⊢
  omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  {n : Nat} (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
  (input : Input pair.modulus) (count : Nat)

include input positive in
/-- The paid original-source execution still obeys the original same-bit linear ceiling. -/
lemma borrowedRun_classical_sameBit_le_linear
    (path : (borrowedRun base noQuantum pair.modulus count).code.Path) :
    classicalWeight ((borrowedRun base noQuantum pair.modulus count).code.resourcePool path) ≤
      count * (2 ^ 52 * n + 1) := by
  have actual := ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (borrowedRun_pool_le base noQuantum pair.modulus input count path)
  change classicalWeight ((borrowedRun base noQuantum pair.modulus count).code.resourcePool path)
    ≤ classicalWeight (completedEventBudget pair.modulus count) at actual
  rw [completedBudget_weight] at actual
  exact actual.trans (Nat.mul_le_mul_left count (paidBatch_sameBit_le_linear pair positive))

include input positive in
/-- The original cubic bound also retains all new paid classical operands on the same run. -/
lemma borrowedRun_classical_sameBit_le_cubic
    (path : (borrowedRun base noQuantum pair.modulus count).code.Path) :
    classicalWeight ((borrowedRun base noQuantum pair.modulus count).code.resourcePool path) ≤
      2 ^ 54 * count * n ^ 3 + 2 := by
  have linear := borrowedRun_classical_sameBit_le_linear base noQuantum pair positive input count
    path
  have power : n ≤ n ^ 3 := by nlinarith [Nat.le_mul_self n]
  have one : 1 ≤ n ^ 3 := positive.trans power
  have batch : 2 ^ 52 * n + 1 ≤ 2 ^ 54 * n ^ 3 := by omega
  have cumulative := Nat.mul_le_mul_left count batch
  exact linear.trans (cumulative.trans (by
    rw [Nat.mul_left_comm count, Nat.mul_assoc]
    exact Nat.le_add_right _ _))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
