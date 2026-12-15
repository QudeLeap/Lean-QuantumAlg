/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.QuantumTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Events
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Events

/-! # Quantum event coordinates of actual measured RSA setup and recovery -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

/-- The physical bank emits its actual preparation dimensions and at most one seed X. -/
def preparationQuantumBudget (width : Nat) : ResourcePool Model :=
  ResourcePool.ofCounts
    [(.preparation (2 : ℕ+), 2 * width + 4), (.gate .singleQubit, 1)]

variable [configuration : Configuration]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

omit configuration in
private lemma setupBudget_quantumLedgerWeight :
    ResourcePool.weightedCount Circuit.quantumLedgerWeight (Trial.setupEnvelope N) = 0 := by
  rw [Trial.setupEnvelope, ResourcePool.weightedCount_add]
  have initial : ResourcePool.weightedCount Circuit.quantumLedgerWeight
      (ResourcePool.ofList (Trial.setupPrefixTrace N)) = 0 := rfl
  have power : ResourcePool.weightedCount Circuit.quantumLedgerWeight
      (Modular.NativePower.Runtime.eventEnvelope Model (arithmeticBits N)
        (arithmeticBits N + 1)) = 0 :=
    LatticeFixedBatchRecoveryMachine.nativePowerRuntime_nativeWeight_zero
      (model := Model) (arithmeticBits N) (arithmeticBits N + 1)
  exact congrArg₂ Nat.add initial power

private lemma setupBatch_quantumPool_zero (count : Nat) (batch : Fin count)
    (path : (setupBatch base noQuantum N modulus count batch).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent (setupBatch base noQuantum N modulus count batch)
      path = 0 :=
  Circuit.projectedPool_eq_zero_of_weight Circuit.keepQuantumEvent _ path
    (Trial.setupEnvelope N) (setupBatch_pool_le base noQuantum N modulus count batch path)
    (setupBudget_quantumLedgerWeight N)

private lemma recover_quantumPool_zero (input : Input N) (count : Nat) (batch : Fin count)
    (path : (recover base noQuantum N modulus input count batch).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent
      (recover base noQuantum N modulus input count batch) path = 0 :=
  LatticeFixedBatchRecoveryMachine.runtimeInto_quantumPool_zero input _ _ _ _ path

omit configuration in
private lemma selectBudget_quantumLedgerWeight (count : Nat) :
    ResourcePool.weightedCount Circuit.quantumLedgerWeight
      (FirstAccepted.Direct.Optional.Allocation.eventEnvelope Model (modulusBits N) count) = 0 := by
  simp only [FirstAccepted.Direct.Optional.Allocation.eventEnvelope,
    FirstAccepted.Direct.Optional.eventEnvelope, FirstAccepted.Direct.copyTrace,
    ResourcePool.scale, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_ofList, ResourcePool.weightedCount_singleton,
    Circuit.quantumLedgerWeight, Circuit.keepQuantumEvent, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rfl

private lemma select_quantumPool_zero (count : Nat)
    (path : (select base noQuantum N count).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent (select base noQuantum N count) path = 0 :=
  Circuit.projectedPool_eq_zero_of_weight Circuit.keepQuantumEvent _ path _
    (FirstAccepted.Direct.Optional.Allocation.into_pool_le _ _ path)
    (selectBudget_quantumLedgerWeight N count)

private lemma prepareBank_quantumPool_le (count : Nat)
    (path : (prepareBank base noQuantum N modulus count).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent (prepareBank base noQuantum N modulus count)
      path ≤ preparationQuantumBudget (arithmeticBits N) := by
  let frame := callerContext base N count
  let noWires := caller_noQuantum base noQuantum N count
  let width := arithmeticBits N
  let input := frameModulus N count modulus
  let code := Preparation.runtimePrepare frame noWires (shortLogBits N) (tradeoffBits N) width input
  have bound := Circuit.projectedPool_le_filter Circuit.keepQuantumEvent code path _
    (Preparation.runtimePrepare_pool_le frame noWires _ _ width input path)
  have quantum :
      (Preparation.runtimePrepareEventBudget width).filter
        (fun event => Circuit.keepQuantumEvent event = true) = preparationQuantumBudget width := by
    apply Multiset.ext.mpr
    intro event
    rw [Multiset.count_filter]
    change (if Circuit.keepQuantumEvent event = true then
      ResourcePool.count event (Preparation.runtimePrepareEventBudget width) else 0) =
        ResourcePool.count event (preparationQuantumBudget width)
    cases event <;> simp [Preparation.runtimePrepareEventBudget, Preparation.seedEventBudget,
      Preparation.seedClassicalTrace, preparationQuantumBudget, Circuit.keepQuantumEvent]
    split_ifs <;> omega
  exact bound.trans_eq quantum

private lemma allocate_quantumPool_zero (count : Nat)
    (path : (allocate base N count).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent (allocate base N count) path = 0 := by
  unfold Circuit.projectedPool
  rw [allocation_trace]
  rfl

private lemma opening_quantumPool (later : Nat)
    (path : (firstMemberPrefix base noQuantum N modulus later).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent
      (firstMemberPrefix base noQuantum N modulus later) path ≤
        preparationQuantumBudget (arithmeticBits N) := by
  let count := later + 1
  let reserve := allocate base N count
  let source := firstSource base N modulus later
  let prep := prepareBank base noQuantum N modulus count
  let configure := setupBatch base noQuantum N modulus count 0
  let selection : (reserve.seq (source.seq (prep.seq configure))).Path := path
  have sourceZero : Circuit.projectedPool Circuit.keepQuantumEvent source selection.2.1 = 0 :=
    Source.draw_quantumPool_zero N _ _ _ selection.2.1
  have prepFit := prepareBank_quantumPool_le base noQuantum N modulus count selection.2.2.1
  have configureZero := setupBatch_quantumPool_zero base noQuantum N modulus count 0
    selection.2.2.2
  have reserved := allocate_quantumPool_zero base N count selection.1
  change Circuit.projectedPool Circuit.keepQuantumEvent
    (reserve.seq (source.seq (prep.seq configure))) selection ≤ _
  rw [Circuit.projectedPool_seq, Circuit.projectedPool_seq, Circuit.projectedPool_seq,
    reserved, sourceZero, configureZero, add_zero, zero_add, zero_add]
  exact prepFit

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
