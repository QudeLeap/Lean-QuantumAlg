/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Sampling.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources

/-! # The physical sample bank and its complete borrowed-modulus recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev recoveryEventBudget (N : Nat) : ResourcePool (model N) :=
  LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope N (arithmeticBits N + 1) 14

/-- The first physical sample bank charges the same actual factor recovery as every later batch. -/
def initialBatchEventBudget (N : Nat) : ResourcePool (model N) :=
  initialSamplingEventBudget N + recoveryEventBudget N

/-- Every later batch pays the original reuse and the complete native factor recovery. -/
def reusedBatchEventBudget (N : Nat) : ResourcePool (model N) :=
  laterSamplingEventBudget N + recoveryEventBudget N

/-- Sampling retains native parallel clock expressions, then the paid recovery completes. -/
def initialBatchDepthBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  initialSamplingDepthBudget N duration +
    ResourcePool.weightedCount duration (recoveryEventBudget N)

/-- Reuse samples and then recovers with the same independent native recovery allowance. -/
def reusedBatchDepthBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  laterSamplingDepthBudget N duration + ResourcePool.weightedCount duration (recoveryEventBudget N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

include input in
private lemma batchRecover_pool_le (path : (batchRecover base noQuantum N modulus).Path) :
    (batchRecover base noQuantum N modulus).resourcePool path ≤ recoveryEventBudget N :=
  LatticeFixedBatchRecoveryMachine.runtimeInto_pool_le (model := model N)
    input (bankModulus base noQuantum N modulus) (Batch.Recovery.parameter base noQuantum N)
    (Batch.Recovery.terminals base noQuantum N) (Batch.factorRef base noQuantum N) path

include input in
/-- The actual initial batch meets the combined fixed-coordinate allowance on every path. -/
lemma initialBatch_pool_le (path : (initialBatch base noQuantum N modulus).Path) :
    (initialBatch base noQuantum N modulus).resourcePool path ≤ initialBatchEventBudget N :=
  LatticeFixedBatchRecoveryMachine.seq_pool_le
    (initialSampleBatch base noQuantum N modulus) (batchRecover base noQuantum N modulus) path
    (initialSampling_pool_le base noQuantum N modulus path.1)
    (batchRecover_pool_le base noQuantum N modulus input path.2)

include input in
/-- The actual later batch meets the fixed-coordinate allowance on every path. -/
lemma reusedBatch_pool_le (path : (reusedBatch base noQuantum N modulus).Path) :
    (reusedBatch base noQuantum N modulus).resourcePool path ≤ reusedBatchEventBudget N :=
  LatticeFixedBatchRecoveryMachine.seq_pool_le
    (laterSampleBatch base noQuantum N modulus) (batchRecover base noQuantum N modulus) path
    (laterSampling_pool_le base noQuantum N modulus path.1)
    (batchRecover_pool_le base noQuantum N modulus input path.2)

include input in
private lemma batchRecover_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (batchRecover base noQuantum N modulus).Path) :
    (batchRecover base noQuantum N modulus).depth duration path ≤
      ResourcePool.weightedCount duration (recoveryEventBudget N) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path
    (batchRecover_pool_le base noQuantum N modulus input path)

include input in
/-- Sampling is followed by exactly the same chronological factor recovery. -/
lemma initialBatch_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (initialBatch base noQuantum N modulus).Path) :
    (initialBatch base noQuantum N modulus).depth duration path ≤
      initialBatchDepthBudget N duration :=
  Nat.add_le_add (initialSampling_depth_le base noQuantum N modulus duration path.1)
    (batchRecover_depth_le base noQuantum N modulus input duration path.2)

include input in
/-- Later reuse retains its own native readout dependencies and the same recovery schedule. -/
lemma reusedBatch_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (reusedBatch base noQuantum N modulus).Path) :
    (reusedBatch base noQuantum N modulus).depth duration path ≤
      reusedBatchDepthBudget N duration :=
  Nat.add_le_add (laterSampling_depth_le base noQuantum N modulus duration path.1)
    (batchRecover_depth_le base noQuantum N modulus input duration path.2)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
