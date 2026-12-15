/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Sampling.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.ScratchAllowance
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Space

/-! # The complete borrowed-modulus batch fits the original live capacity -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private lemma samplingScratch_le_recovery (N : Nat) :
    samplingScratch N ≤ Batch.Recovery.scratchSpace N :=
  SpacePool.max_le
    (SpacePool.le_max_left (Batch.scratchSpace N) (Batch.Recovery.recoverySpace N))
    ((observationScratchSpace_le_recoverySpace N).trans
      (SpacePool.le_max_right (Batch.scratchSpace N) (Batch.Recovery.recoverySpace N)))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma sampling_resident_allowance :
    samplingResidentCap base noQuantum N ≤
      Batch.Recovery.additionalSpace N + base.residentSpace := by
  unfold samplingResidentCap
  rw [Batch.declaredBatch_context_residentSpace base noQuantum N]
  have scratch := add_le_add_right (samplingScratch_le_recovery N)
    (Batch.retainedSpace N + base.residentSpace)
  refine scratch.trans_eq ?_
  unfold Batch.Recovery.additionalSpace
  ac_rfl

include input in
private lemma batchRecover_resident_le (path : (batchRecover base noQuantum N modulus).Path) :
    (batchRecover base noQuantum N modulus).peakResidentSpace path ≤
      Batch.Recovery.additionalSpace N + base.residentSpace := by
  have recovered := LatticeFixedBatchRecoveryMachine.runtimeInto_resident_le
    (model := model N) input (bankModulus base noQuantum N modulus)
    (Batch.Recovery.parameter base noQuantum N) (Batch.Recovery.terminals base noQuantum N)
    (Batch.factorRef base noQuantum N) path
  refine recovered.trans ?_
  rw [Batch.declaredBatch_context_residentSpace base noQuantum N]
  exact Batch.Recovery.recovery_allowance N base.residentSpace

include input in
/-- The actual first batch retains all original resident roles at the previous cap. -/
lemma initialBatch_resident_le (path : (initialBatch base noQuantum N modulus).Path) :
    (initialBatch base noQuantum N modulus).peakResidentSpace path ≤
      Batch.Recovery.additionalSpace N + base.residentSpace := by
  have sampled := (initialSampling_resident_le base noQuantum N modulus path.1).trans
    (sampling_resident_allowance base noQuantum N)
  have recovered := batchRecover_resident_le base noQuantum N modulus input path.2
  exact (Circuit.peakResidentSpace_seq (initialSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path).le.trans (SpacePool.max_le sampled recovered)

include input in
/-- Every later batch retains the same original fixed resident roles. -/
lemma reusedBatch_resident_le (path : (reusedBatch base noQuantum N modulus).Path) :
    (reusedBatch base noQuantum N modulus).peakResidentSpace path ≤
      Batch.Recovery.additionalSpace N + base.residentSpace := by
  have sampled := (laterSampling_resident_le base noQuantum N modulus path.1).trans
    (sampling_resident_allowance base noQuantum N)
  have recovered := batchRecover_resident_le base noQuantum N modulus input path.2
  exact (Circuit.peakResidentSpace_seq (laterSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path).le.trans (SpacePool.max_le sampled recovered)

private lemma sampling_auxiliary_allowance :
    samplingAuxiliaryCap base noQuantum N ≤
      Batch.Recovery.additionalSpace N + base.auxiliarySpace := by
  unfold samplingAuxiliaryCap
  rw [Batch.declaredBatch_context_auxiliarySpace base noQuantum N]
  have scratch := add_le_add_right (samplingScratch_le_recovery N)
    (Batch.retainedSpace N + base.auxiliarySpace)
  refine scratch.trans_eq ?_
  unfold Batch.Recovery.additionalSpace
  ac_rfl

include input in
private lemma batchRecover_auxiliary_le (path : (batchRecover base noQuantum N modulus).Path) :
    (batchRecover base noQuantum N modulus).peakAuxiliarySpace path ≤
      Batch.Recovery.additionalSpace N + base.auxiliarySpace := by
  have recovered := LatticeFixedBatchRecoveryMachine.runtimeInto_auxiliary_le
    (model := model N) input (bankModulus base noQuantum N modulus)
    (Batch.Recovery.parameter base noQuantum N) (Batch.Recovery.terminals base noQuantum N)
    (Batch.factorRef base noQuantum N) path
  refine recovered.trans ?_
  rw [Batch.declaredBatch_context_auxiliarySpace base noQuantum N]
  exact Batch.Recovery.recovery_allowance N base.auxiliarySpace

include input in
/-- The actual first batch retains all original auxiliary roles at the previous cap. -/
lemma initialBatch_auxiliary_le (path : (initialBatch base noQuantum N modulus).Path) :
    (initialBatch base noQuantum N modulus).peakAuxiliarySpace path ≤
      Batch.Recovery.additionalSpace N + base.auxiliarySpace := by
  have sampled := (initialSampling_auxiliary_le base noQuantum N modulus path.1).trans
    (sampling_auxiliary_allowance base noQuantum N)
  have recovered := batchRecover_auxiliary_le base noQuantum N modulus input path.2
  exact (Circuit.peakAuxiliarySpace_seq (initialSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path).le.trans (SpacePool.max_le sampled recovered)

include input in
/-- Every later batch retains the same original fixed auxiliary roles. -/
lemma reusedBatch_auxiliary_le (path : (reusedBatch base noQuantum N modulus).Path) :
    (reusedBatch base noQuantum N modulus).peakAuxiliarySpace path ≤
      Batch.Recovery.additionalSpace N + base.auxiliarySpace := by
  have sampled := (laterSampling_auxiliary_le base noQuantum N modulus path.1).trans
    (sampling_auxiliary_allowance base noQuantum N)
  have recovered := batchRecover_auxiliary_le base noQuantum N modulus input path.2
  exact (Circuit.peakAuxiliarySpace_seq (laterSampleBatch base noQuantum N modulus)
    (batchRecover base noQuantum N modulus) path).le.trans (SpacePool.max_le sampled recovered)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
