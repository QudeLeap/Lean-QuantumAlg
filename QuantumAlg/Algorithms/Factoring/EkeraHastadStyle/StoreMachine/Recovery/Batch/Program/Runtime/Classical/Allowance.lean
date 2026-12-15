/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted

/-! # Comparative classical allowances for the actual borrowed-input recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open ClassicalRoutines ClassicalRoutines.Modular.NativePower

noncomputable section

attribute [local irreducible] LatticeCandidateScan.offsets

private abbrev classicalWeight {model : ExecutionModel} : ResourcePool model → Nat :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight

variable {model : ExecutionModel} [BitWord.Selected model]

private lemma runtimePower_weight (width exponentWidth : Nat) :
    classicalWeight (Runtime.eventEnvelope model width exponentWidth) = 4 + 6 * exponentWidth := by
  simp only [Runtime.eventEnvelope, exponentEnvelope, bitEnvelope, multiplyEnvelope,
    classicalWeight, ResourcePool.scale, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
    Resource.Event.classicalOperationWeight, Nat.mul_one]
  omega

private lemma power_overhead (width exponentWidth : Nat) :
    classicalWeight (Runtime.eventEnvelope model width exponentWidth) ≤
      classicalWeight (Modular.NativePower.eventEnvelope model width exponentWidth) + 4 := by
  simp only [Runtime.eventEnvelope, Modular.NativePower.eventEnvelope, classicalWeight,
    ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight, Nat.mul_one]
  omega

private lemma setup_overhead (sourceWidth width : Nat) :
    classicalWeight (LatticeCandidateModularSetup.runtimeSetupEnvelope model sourceWidth width) ≤
      classicalWeight (LatticeCandidateModularSetup.setupEventEnvelope model width) + 9 := by
  have power := power_overhead (model := model) width width
  dsimp only [classicalWeight] at power
  simp only [LatticeCandidateModularSetup.runtimeSetupEnvelope,
    LatticeCandidateModularSetup.setupEventEnvelope,
    LatticeCandidateModularSetup.prepareEnvelope, LatticeCandidateModularSetup.runtimePrepareTrace,
    classicalWeight, ResourcePool.weightedCount_add, ResourcePool.weightedCount_ofList,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Resource.Event.classicalOperationWeight]
  omega

private lemma slot_overhead (width modulusWidth : Nat) (point : NumberTheory.IntegerPoint3) :
    classicalWeight (LatticeCandidateSlotMachine.runtimeEventEnvelope model width
      modulusWidth point) ≤
    classicalWeight (LatticeCandidateSlotMachine.candidateSlotEventEnvelope model width
      modulusWidth point) + 4 := by
  have power := power_overhead (model := model) modulusWidth width
  dsimp only [classicalWeight] at power
  simp only [LatticeCandidateSlotMachine.runtimeEventEnvelope,
    LatticeCandidateSlotMachine.candidateSlotEventEnvelope,
    LatticeCandidatePowerMachine.runtimeEventEnvelope,
    LatticeCandidatePowerMachine.candidatePowerEventEnvelope, classicalWeight,
    ResourcePool.weightedCount_add]
  omega

private lemma offsets_overhead (width modulusWidth : Nat)
    (points : List NumberTheory.IntegerPoint3) :
    classicalWeight (LatticeCandidateScan.runtimeOffsetsEnvelope model width modulusWidth
      points) ≤
    classicalWeight (LatticeCandidateScan.offsetsEventEnvelope model width modulusWidth points) +
      4 * points.length := by
  induction points with
  | nil =>
      simp [LatticeCandidateScan.runtimeOffsetsEnvelope, LatticeCandidateScan.offsetsEventEnvelope]
  | cons point rest prior =>
      have here := slot_overhead (model := model) width modulusWidth point
      dsimp only [classicalWeight] at here prior
      simp only [LatticeCandidateScan.runtimeOffsetsEnvelope,
        LatticeCandidateScan.offsetsEventEnvelope, classicalWeight, ResourcePool.weightedCount_add,
        List.length_cons]
      omega

/-- Charging every new bounded input operation preserves the scope of the old estimate. -/
private lemma runtimeRecovery_classical_overhead (N sourceWidth : Nat) :
    classicalWeight (runtimeEventEnvelope (model := model) N sourceWidth 14) ≤
      classicalWeight (LatticeFixedBatchRecoveryMachine.eventEnvelope (model := model) N 14) +
        194250000 := by
  have setup := setup_overhead (model := model) sourceWidth (modulusBits N)
  have scans := offsets_overhead (model := model) (LatticePairCandidateRecovery.Width N)
    (modulusBits N) LatticeCandidateScan.offsets.toList
  have length : LatticeCandidateScan.offsets.toList.length = 404685 :=
    (List.Vector.toList_length LatticeCandidateScan.offsets).trans rfl
  have pairCount : LatticePairRecoveryFold.PairCount 14 = 120 := rfl
  rw [length] at scans
  dsimp only [classicalWeight, LatticePairCandidateRecovery.Width, LatticeWideLllMachine.Width]
    at scans setup
  simp only [runtimeEventEnvelope, runtimeSharedEnvelope, runtimePairsEnvelope, runtimePairEnvelope,
    runtimePairPrefixEnvelope, runtimeScanEnvelope, LatticeFixedBatchRecoveryMachine.eventEnvelope,
    LatticeBatchRecoveryWorkspaceBody.eventEnvelope,
    LatticeSharedQuadraticInitialization.eventEnvelope,
    LatticeBatchRecoveryEndpoint.eventEnvelope, LatticeBatchRecoveryTail.eventEnvelope,
    LatticePairRecoveryFold.eventEnvelope, LatticePairReusableRecovery.eventEnvelope,
    LatticePairFactorRecovery.eventEnvelope, LatticePairCandidateRecovery.recoveryEventEnvelope,
    LatticePairCandidateRecovery.prefixEventEnvelope,
    LatticePairCandidateRecovery.sharedEventEnvelope,
    LatticeCandidateScanInitialized.initializedScanEventEnvelope,
    LatticeCandidateScan.scanEventEnvelope,
    ResourcePool.scale, classicalWeight, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_nsmul, pairCount, LatticePairCandidateRecovery.Width,
    LatticeWideLllMachine.Width]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
