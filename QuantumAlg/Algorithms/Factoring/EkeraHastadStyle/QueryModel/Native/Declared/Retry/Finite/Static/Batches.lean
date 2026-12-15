/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.StaticSize
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the original completed first and later EH batches -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

open LatticeFixedBatchRecoveryMachine in
/-- The initial batch includes selector allocation, all stored observations and the final reset. -/
def originalFirstCompletedSize (N : Nat) : Nat :=
  Batch.firstObservationBatchSize N + originalRecoverySizeLimit N 14 +
    originalResetSizeLimit N + 22

open LatticeFixedBatchRecoveryMachine in
/-- A reused batch counts its redraw, every recovery pair and both selection arms. -/
def originalNextCompletedSize (N : Nat) : Nat :=
  Batch.nextObservationBatchSize N + originalRecoverySizeLimit N 14 +
    originalResetSizeLimit N + 14

/-- The completed schedule has exactly the requested static repetitions, including count zero. -/
def originalCompletedSize (N : Nat) : Nat → Nat
  | 0 => 1
  | laterCount + 1 =>
      originalFirstCompletedSize N + 2 + laterCount * (originalNextCompletedSize N + 1)

private lemma sequence_size_le {execution : ExecutionModel}
    {first intermediate last : RuntimeCtx execution.kind}
    (before : Circuit execution first intermediate) (after : Circuit execution intermediate last)
    {beforeCap afterCap : Nat}
    (beforeSize : before.size ≤ beforeCap) (afterSize : after.size ≤ afterCap) :
    (before.seq after).size ≤ 1 + beforeCap + afterCap := by
  rw [Circuit.circuit_seq_size]
  omega

private lemma optional_size {execution : ExecutionModel} [BitWord.Selected execution]
    {ctx : RuntimeCtx execution.kind} {width : Nat}
    (read : CInputRef ctx (.option (.unsignedWord width))) (refs : Optional.Refs ctx width) :
    (Optional.into (model := execution) read refs).size = 9 := by
  simp only [Optional.into, ClassicalRoutines.FirstAccepted.Direct.into, pendingArm, copyBody,
    Circuit.circuit_ifBit_size, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size]
  rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

private lemma recovery_size_le :
    (Batch.Recovery.into base noQuantum N input).size ≤
      LatticeFixedBatchRecoveryMachine.originalRecoverySizeLimit N 14 := by
  unfold Batch.Recovery.into
  exact LatticeFixedBatchRecoveryMachine.originalInto_size_le
    (model := model N) (additionalMembers := 14) input _ _ _

private lemma select_size : (Retry.select base noQuantum N).size = 9 := by
  unfold Retry.select
  exact optional_size (execution := model N)
    (.storage (Retry.factorRef base noQuantum N).toCStorageRef)
    (Retry.selectionRefs base noQuantum N)

private lemma terminal_reset_size_le :
    (Cleanup.reset base noQuantum N).size ≤ originalResetSizeLimit N :=
  originalReset_size_le (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N) N

/-- The exact initial syntax charges the historical identity, paid pack, and complete bank reset. -/
lemma originalFirstCompleted_size_le :
    (((Retry.first base noQuantum N input).seq
        ((Circuit.id (model := model N) _).seq (Retry.pack base noQuantum N))).seq
      (Cleanup.reset base noQuantum N)).size ≤ originalFirstCompletedSize N := by
  let caller := Retry.callerContext base N
  let empty := Retry.caller_empty base noQuantum N
  let allocated := Native.Retry.Slots.allocate (model := model N) base (modulusBits N)
  let observed := Batch.code caller empty N
  let recovered := Batch.Recovery.into caller empty N input
  let selected := Retry.select base noQuantum N
  let packed := Retry.pack base noQuantum N
  let reset := Cleanup.reset base noQuantum N
  have a : allocated.size ≤ 5 := le_rfl
  have b : observed.size ≤ Batch.firstObservationBatchSize N :=
    Batch.firstObservationBatch_size_le caller empty N
  have c : recovered.size ≤ LatticeFixedBatchRecoveryMachine.originalRecoverySizeLimit N 14 :=
    recovery_size_le caller empty N input
  have d : selected.size ≤ 9 := (select_size base noQuantum N).le
  have e : packed.size ≤ 1 := le_rfl
  have f : reset.size ≤ originalResetSizeLimit N := terminal_reset_size_le base noQuantum N
  have first := sequence_size_le allocated _ a
    (sequence_size_le (observed.seq recovered) selected (sequence_size_le _ _ b c) d)
  let idle : Circuit (model N) (Retry.context base noQuantum N)
      (Retry.context base noQuantum N) := .id _
  have identity : idle.size ≤ 1 :=
    (Circuit.circuit_id_size (model := model N) (allowAllocation := true)
      (Retry.context base noQuantum N)).le
  have packedSize := sequence_size_le idle packed identity e
  have bound := sequence_size_le _ reset (sequence_size_le _ _ first packedSize) f
  refine bound.trans ?_
  unfold originalFirstCompletedSize
  omega

/-- The exact later syntax pays one selector, one pack, and the complete original bank reset. -/
lemma originalNextCompleted_size_le :
    (Cleanup.nextCompletedCode base noQuantum N input).size ≤ originalNextCompletedSize N := by
  let caller := Retry.callerContext base N
  let empty := Retry.caller_empty base noQuantum N
  let observed := Batch.nextBatch caller empty N
  let recovered := Batch.Recovery.into caller empty N input
  let selected := Retry.select base noQuantum N
  let packed := Retry.pack base noQuantum N
  let reset := Cleanup.reset base noQuantum N
  have b : observed.size ≤ Batch.nextObservationBatchSize N :=
    Batch.nextObservationBatch_size_le caller empty N
  have c : recovered.size ≤ LatticeFixedBatchRecoveryMachine.originalRecoverySizeLimit N 14 :=
    recovery_size_le caller empty N input
  have d : selected.size ≤ 9 := (select_size base noQuantum N).le
  have e : packed.size ≤ 1 := le_rfl
  have f : reset.size ≤ originalResetSizeLimit N := terminal_reset_size_le base noQuantum N
  have next := sequence_size_le (observed.seq recovered) selected (sequence_size_le _ _ b c) d
  have bound := sequence_size_le _ reset (sequence_size_le _ packed next e) f
  refine bound.trans ?_
  unfold originalNextCompletedSize
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
