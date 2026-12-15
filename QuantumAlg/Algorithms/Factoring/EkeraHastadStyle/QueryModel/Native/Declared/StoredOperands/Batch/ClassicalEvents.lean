/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Complete.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates

/-! # The actual paid sampler and lattice recovery add only classical native coordinates -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

section

variable {execution : ExecutionModel} [BitWord.Selected execution]
  (event : Resource.Event execution) (outside : ∀ label, event ≠ .classicalOperation label)

include outside

private lemma power_outside_zero (width exponentWidth : Nat) :
    ResourcePool.count event (Modular.NativePower.Runtime.eventEnvelope
      execution width exponentWidth) = 0 := by
  simp [Modular.NativePower.Runtime.eventEnvelope, Modular.NativePower.exponentEnvelope,
    Modular.NativePower.bitEnvelope, Modular.NativePower.multiplyEnvelope, outside, eq_comm]

private lemma setup_outside_zero (sourceWidth width : Nat) :
    ResourcePool.count event (LatticeCandidateModularSetup.runtimeSetupEnvelope
      execution sourceWidth width) = 0 := by
  rw [LatticeCandidateModularSetup.runtimeSetupEnvelope, ResourcePool.count_add,
    power_outside_zero event outside]
  simp [LatticeCandidateModularSetup.runtimePrepareTrace, outside, eq_comm]

private lemma runtimeSlot_outside_zero (coordinateWidth width : Nat)
    (offset : NumberTheory.IntegerPoint3) :
    ResourcePool.count event (LatticeCandidateSlotMachine.runtimeEventEnvelope
      execution coordinateWidth width offset) = 0 := by
  have original := slot_zero event outside coordinateWidth width offset
  simp only [LatticeCandidateSlotMachine.candidateSlotEventEnvelope, ResourcePool.count_add]
    at original
  simp only [LatticeCandidateSlotMachine.runtimeEventEnvelope,
    LatticeCandidatePowerMachine.runtimeEventEnvelope, ResourcePool.count_add,
    power_outside_zero event outside, ResourcePool.count_singleton_of_ne (outside _)]
  omega

private lemma runtimeOffsets_outside_zero (coordinateWidth width : Nat)
    (offsets : List NumberTheory.IntegerPoint3) :
    ResourcePool.count event
      (LatticeCandidateScan.runtimeOffsetsEnvelope execution coordinateWidth width offsets) =
      0 := by
  induction offsets with
  | nil => exact ResourcePool.count_zero _
  | cons offset rest prior =>
    simp only [LatticeCandidateScan.runtimeOffsetsEnvelope, ResourcePool.count_add,
      runtimeSlot_outside_zero event outside, prior, Nat.add_zero]

private lemma recovery_outside_zero (N sourceWidth : Nat) :
    ResourcePool.count event
      (LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope N sourceWidth 14) = 0 := by
  have old := declared_recovery_count_eq_zero event outside N 14
  simp only [LatticeFixedBatchRecoveryMachine.eventEnvelope,
    LatticeBatchRecoveryWorkspaceBody.eventEnvelope,
    LatticeSharedQuadraticInitialization.eventEnvelope,
    LatticeBatchRecoveryEndpoint.eventEnvelope, LatticeBatchRecoveryTail.eventEnvelope,
    LatticePairRecoveryFold.eventEnvelope, LatticePairReusableRecovery.eventEnvelope,
    LatticePairFactorRecovery.eventEnvelope, LatticePairCandidateRecovery.recoveryEventEnvelope,
    LatticePairCandidateRecovery.prefixEventEnvelope,
    LatticePairCandidateRecovery.sharedEventEnvelope,
    LatticeCandidateScanInitialized.initializedScanEventEnvelope,
    ResourcePool.count_add, ResourcePool.count_scale] at old
  have pairCount : LatticePairRecoveryFold.PairCount 14 = 120 := rfl
  rw [pairCount] at old
  simp only [LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope,
    LatticeFixedBatchRecoveryMachine.runtimeSharedEnvelope,
    LatticeFixedBatchRecoveryMachine.runtimePairsEnvelope,
    LatticeFixedBatchRecoveryMachine.runtimePairEnvelope,
    LatticeFixedBatchRecoveryMachine.runtimePairPrefixEnvelope,
    LatticeFixedBatchRecoveryMachine.runtimeScanEnvelope, ResourcePool.count_add,
    ResourcePool.count_scale, pairCount, runtimeOffsets_outside_zero event outside,
    setup_outside_zero event outside]
  omega

end

private lemma draw_outside_zero (N : Nat)
    (sourceEvent : Resource.Event (model N))
    (separated : ∀ label, sourceEvent ≠ .classicalOperation label) :
    ResourcePool.count sourceEvent (drawPool N) = 0 := by
  have old := declared_source_count_eq_zero sourceEvent separated N
  simp only [ShorStyle.Canonical.Sampler.Retained.nativeEnvelope,
    ShorStyle.Canonical.Sampler.Program.nativeEnvelope, ResourcePool.count_add] at old
  simp only [drawPool, StoredSource.drawEventBudget, StoredSource.loaderEvent,
    StoredSource.remainingEvents, ResourcePool.count_add,
    ResourcePool.count_singleton_of_ne (separated _)]
  simp only [StoredTarget.targetModel, paidOracle, model, modulusBits, residueProposalCount]
    at old ⊢
  omega

private lemma weight_zero_of_classical {model : ExecutionModel} (pool : ResourcePool model)
    (absent : ∀ event : Resource.Event model,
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
    exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr emitted)) zero)
  | oracle coordinate =>
    have zero := absent (.oracle coordinate) (fun _ => by simp)
    exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr emitted)) zero)

private lemma draw_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration (drawPool N) = 0 :=
  weight_zero_of_classical _
    (fun event outsideClassical => draw_outside_zero N event outsideClassical)

private lemma recovery_quantumWeight_zero (N : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration (recoveryEventBudget N) = 0 :=
  weight_zero_of_classical _
    (fun event outsideClassical =>
      recovery_outside_zero event outsideClassical N (arithmeticBits N + 1))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
