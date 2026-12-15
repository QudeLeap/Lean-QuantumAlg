/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # Zero quantum duration of the actual paid lattice recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines ClassicalRoutines.Modular.NativePower

noncomputable section

attribute [local irreducible] LatticeCandidateScan.offsets

private abbrev nativeWeight {model : ExecutionModel} : ResourcePool model → Nat :=
  ResourcePool.weightedCount Circuit.quantumLedgerWeight

variable {model : ExecutionModel} [BitWord.Selected model]

/-- Every fixed native runtime-power instruction is a classical operation. -/
lemma nativePowerRuntime_nativeWeight_zero (width exponentWidth : Nat) :
    nativeWeight (Runtime.eventEnvelope model width exponentWidth) = 0 := by
  simp only [Runtime.eventEnvelope, exponentEnvelope, bitEnvelope, multiplyEnvelope, nativeWeight,
    ResourcePool.scale, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton, Circuit.quantumLedgerWeight, Circuit.keepQuantumEvent,
    Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.zero_add]

private lemma power_nativeWeight (width exponentWidth : Nat) :
    nativeWeight (Runtime.eventEnvelope model width exponentWidth) =
      nativeWeight (Modular.NativePower.eventEnvelope model width exponentWidth) := by
  simp only [Runtime.eventEnvelope, Modular.NativePower.eventEnvelope, nativeWeight,
    ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
    ConstantWord.incrementEvent, ResourcePool.scale, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
    Circuit.quantumLedgerWeight, Circuit.keepQuantumEvent, Bool.false_eq_true, ite_false,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]

private lemma setup_nativeWeight (sourceWidth width : Nat) :
    nativeWeight (LatticeCandidateModularSetup.runtimeSetupEnvelope model sourceWidth width) =
      nativeWeight (LatticeCandidateModularSetup.setupEventEnvelope model width) := by
  simpa only [LatticeCandidateModularSetup.runtimeSetupEnvelope,
    LatticeCandidateModularSetup.setupEventEnvelope, LatticeCandidateModularSetup.prepareEnvelope,
    LatticeCandidateModularSetup.runtimePrepareTrace, nativeWeight, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_ofList, ConstantWord.envelope, ConstantWord.bitEnvelope,
    ConstantWord.shiftEvent, ConstantWord.incrementEvent, ResourcePool.scale,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Circuit.quantumLedgerWeight,
    Circuit.keepQuantumEvent, Bool.false_eq_true, ite_false,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add] using
    (power_nativeWeight (model := model) width width)

private lemma slot_nativeWeight (width modulusWidth : Nat)
    (point : NumberTheory.IntegerPoint3) :
    nativeWeight (LatticeCandidateSlotMachine.runtimeEventEnvelope model width
      modulusWidth point) =
      nativeWeight (LatticeCandidateSlotMachine.candidateSlotEventEnvelope model width
        modulusWidth point) := by
  have power := power_nativeWeight (model := model) modulusWidth width
  simp only [LatticeCandidateSlotMachine.runtimeEventEnvelope,
    LatticeCandidateSlotMachine.candidateSlotEventEnvelope,
    LatticeCandidatePowerMachine.runtimeEventEnvelope,
    LatticeCandidatePowerMachine.candidatePowerEventEnvelope, nativeWeight,
    ResourcePool.weightedCount_add] at *
  omega

private lemma offsets_nativeWeight (width modulusWidth : Nat)
    (points : List NumberTheory.IntegerPoint3) :
    nativeWeight (LatticeCandidateScan.runtimeOffsetsEnvelope model width modulusWidth points) =
      nativeWeight (LatticeCandidateScan.offsetsEventEnvelope model width modulusWidth points) := by
  induction points with
  | nil => rfl
  | cons point rest earlier =>
      simpa only [LatticeCandidateScan.runtimeOffsetsEnvelope,
        LatticeCandidateScan.offsetsEventEnvelope, nativeWeight,
        ResourcePool.weightedCount_add] using
        congrArg₂ (· + ·) (slot_nativeWeight (model := model) width modulusWidth point) earlier

private lemma original_nativeWeight_zero (N additionalMembers : Nat) :
    nativeWeight (eventEnvelope (model := model) N additionalMembers) = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event occurs
  cases event with
  | gate coordinate =>
      have absent := OracleModel.Native.Declared.declared_recovery_count_eq_zero
        (.gate coordinate : Resource.Event model) (fun _ => by simp) N additionalMembers
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr occurs)) absent)
  | oracle coordinate =>
      have absent := OracleModel.Native.Declared.declared_recovery_count_eq_zero
        (.oracle coordinate : Resource.Event model) (fun _ => by simp) N additionalMembers
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr occurs)) absent)
  | preparation dimension =>
      have absent := OracleModel.Native.Declared.declared_recovery_count_eq_zero
        (.preparation dimension : Resource.Event model) (fun _ => by simp) N additionalMembers
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr occurs)) absent)
  | measurement dimension =>
      have absent := OracleModel.Native.Declared.declared_recovery_count_eq_zero
        (.measurement dimension : Resource.Event model) (fun _ => by simp) N additionalMembers
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr occurs)) absent)
  | classicalOperation _ | classicalQuery _ => rfl

/-- Paid resize and modular powers preserve the absence of native quantum events in recovery. -/
lemma runtimeEventEnvelope_nativeWeight_zero (N sourceWidth additionalMembers : Nat) :
    nativeWeight (runtimeEventEnvelope (model := model) N sourceWidth additionalMembers) =
      0 := by
  have setup := setup_nativeWeight (model := model) sourceWidth (modulusBits N)
  have scan := offsets_nativeWeight (model := model) (LatticePairCandidateRecovery.Width N)
    (modulusBits N) LatticeCandidateScan.offsets.toList
  have original := original_nativeWeight_zero (model := model) N additionalMembers
  simp only [runtimeEventEnvelope, runtimeSharedEnvelope, runtimePairsEnvelope, runtimePairEnvelope,
    runtimePairPrefixEnvelope, runtimeScanEnvelope, eventEnvelope,
    LatticeBatchRecoveryWorkspaceBody.eventEnvelope,
    LatticeSharedQuadraticInitialization.eventEnvelope, LatticeBatchRecoveryEndpoint.eventEnvelope,
    LatticeBatchRecoveryTail.eventEnvelope, LatticePairRecoveryFold.eventEnvelope,
    LatticePairReusableRecovery.eventEnvelope, LatticePairFactorRecovery.eventEnvelope,
    LatticePairCandidateRecovery.recoveryEventEnvelope,
    LatticePairCandidateRecovery.prefixEventEnvelope,
    LatticePairCandidateRecovery.sharedEventEnvelope,
    LatticeCandidateScanInitialized.initializedScanEventEnvelope,
    LatticeCandidateScan.scanEventEnvelope, ResourcePool.scale, nativeWeight,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul] at *
  rw [setup, scan]
  omega


/-- The actual recovery run cannot emit any quantum coordinate, even a zero-time measurement. -/
lemma runtimeInto_quantumPool_zero {ctx : RuntimeCtx model.kind}
    {N sourceWidth additionalMembers : Nat} (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent
      (runtimeInto (model := model) ctx input modulus parameter terminals result) path = 0 :=
  Circuit.projectedPool_eq_zero_of_weight Circuit.keepQuantumEvent _ _
    (runtimeEventEnvelope N sourceWidth additionalMembers)
    (runtimeInto_pool_le input modulus parameter terminals result path)
    (runtimeEventEnvelope_nativeWeight_zero N sourceWidth additionalMembers)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
