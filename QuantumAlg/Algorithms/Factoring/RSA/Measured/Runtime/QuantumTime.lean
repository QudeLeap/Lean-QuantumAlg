/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Events
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.QuantumTime

/-! # Quantum duration of the chronological paid-input factoring run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical

noncomputable section

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

omit configuration in
private lemma setupBudget_quantumWeight :
    ResourcePool.weightedCount Resource.Event.quantumDuration (Trial.setupEnvelope N) = 0 := by
  rw [Trial.setupEnvelope, ResourcePool.weightedCount_add]
  have prefixWeight : ResourcePool.weightedCount Resource.Event.quantumDuration
      (ResourcePool.ofList (Trial.setupPrefixTrace N)) = 0 := rfl
  have powerWeight : ResourcePool.weightedCount Resource.Event.quantumDuration
      (Modular.NativePower.Runtime.eventEnvelope Model
        (arithmeticBits N) (arithmeticBits N + 1)) = 0 :=
    LatticeFixedBatchRecoveryMachine.nativePowerRuntime_quantumWeight_zero
      (model := Model) (arithmeticBits N) (arithmeticBits N + 1)
  exact congrArg₂ Nat.add prefixWeight powerWeight

private lemma setupBatch_quantumTime_zero (count : Nat) (batch : Fin count)
    (path : (setupBatch base noQuantum N modulus count batch).Path) :
    (setupBatch base noQuantum N modulus count batch).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  have bounded := Circuit.depth_le_weightedCount_of_pool_le
    (setupBatch base noQuantum N modulus count batch) Resource.Event.quantumDuration
    (Trial.setupEnvelope N) path (setupBatch_pool_le base noQuantum N modulus count batch path)
  exact bounded.trans_eq (setupBudget_quantumWeight N)

private lemma recover_quantumTime_zero (input : Input N) (count : Nat) (batch : Fin count)
    (path : (recover base noQuantum N modulus input count batch).Path) :
    (recover base noQuantum N modulus input count batch).quantumTime path = 0 :=
  LatticeFixedBatchRecoveryMachine.runtimeInto_quantumTime_zero input _ _ _ _ path

omit configuration in
private lemma selectBudget_quantumWeight {count : Nat} :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (FirstAccepted.Direct.Optional.Allocation.eventEnvelope Model (modulusBits N) count) = 0 := by
  simp only [FirstAccepted.Direct.Optional.Allocation.eventEnvelope,
    FirstAccepted.Direct.Optional.eventEnvelope, FirstAccepted.Direct.copyTrace,
    ResourcePool.scale, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_ofList, ResourcePool.weightedCount_singleton,
    Resource.Event.quantumDuration, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.zero_add, Nat.mul_zero]

private lemma select_quantumTime_zero (count : Nat)
    (path : (select base noQuantum N count).Path) :
    (select base noQuantum N count).quantumTime path = 0 :=
  Nat.eq_zero_of_le_zero ((Circuit.depth_le_weightedCount_of_pool_le
    (select base noQuantum N count) Resource.Event.quantumDuration
    (FirstAccepted.Direct.Optional.Allocation.eventEnvelope Model (modulusBits N) count) path
    (FirstAccepted.Direct.Optional.Allocation.into_pool_le _ _ path)).trans_eq
      (selectBudget_quantumWeight N))

private lemma nextBatch_quantumTime_eq_members (input : Input N) (count : Nat)
    (batch : Fin count) (path : (nextBatch base noQuantum N modulus input count batch).Path) :
    (nextBatch base noQuantum N modulus input count batch).quantumTime path =
      (members base noQuantum N modulus count batch).quantumTime path.2.2.1 := by
  have source : (nextSource base noQuantum N modulus count batch).quantumTime path.1 = 0 :=
    Source.draw_quantumTime_zero N _ _ _ path.1
  change (nextSource base noQuantum N modulus count batch).quantumTime path.1 +
    ((setupBatch base noQuantum N modulus count batch).quantumTime path.2.1 +
      ((members base noQuantum N modulus count batch).quantumTime path.2.2.1 +
        (recover base noQuantum N modulus input count batch).quantumTime path.2.2.2)) = _
  have recovery := recover_quantumTime_zero base noQuantum N modulus input count batch path.2.2.2
  simp only [source, setupBatch_quantumTime_zero, recovery, Nat.add_zero, Nat.zero_add]

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
