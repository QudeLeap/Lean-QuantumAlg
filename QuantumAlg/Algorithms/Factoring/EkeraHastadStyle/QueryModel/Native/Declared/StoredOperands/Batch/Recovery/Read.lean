/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Recovery.Source

/-!
# The original factor from the same actual borrowed-modulus recovery

The actual sixteen sampled cells determine the same source candidate.
The signed native recovery proof reads the real borrowed modulus and
preserves every protected earlier read jointly with the written factor.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

attribute [local irreducible] LatticeFixedBatchRecoveryMachine.runtimeStep

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private def recoveredRead {shape : CShape}
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (store : Store (Batch.context base noQuantum N)) :=
  (store.read observed, store.read (.storage (factorRef base noQuantum N).toCStorageRef))

/-- The actual factor and original protected read occupy the expected full reference blocks. -/
lemma batchRecover_joint_read {shape : CShape}
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (factorFree : (factorRef base noQuantum N).key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (sourceLaw : (state.toPMF normalized).map (fun entry => entry.1.read
      (sourceRead base noQuantum N)) = sourceDistribution input)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N) :
    ((batchRecover base noQuantum N modulus).execute (sourceEnvironment input)
      Reference state).mapClassical (fun entry => recoveredRead base noQuantum N observed entry.1) =
    state.mapClassical (fun entry => (entry.1.read observed,
      SourceRecovery.packedValue (entry.1.read (sourceRead base noQuantum N)))) := by
  let environment := sourceEnvironment input
  let live := bankModulus base noQuantum N modulus
  let parameter := Recovery.parameter base noQuantum N
  let terminals := Recovery.terminals base noQuantum N
  let destination := factorRef base noQuantum N
  let code := LatticeFixedBatchRecoveryMachine.runtimeInto (model := model N)
    (Batch.context base noQuantum N) input live parameter terminals destination
  let step := LatticeFixedBatchRecoveryMachine.runtimeStep (model := model N)
    input live parameter terminals destination
  let update : Store (Batch.context base noQuantum N) × ((model N).HiddenState × History) → _ :=
    fun entry => let actual := step entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))
  have executed := LatticeFixedBatchRecoveryMachine.runtimeInto_execute (model := model N)
    (environment := environment) input live parameter terminals destination Reference state
  have observedActual := congrArg
    (fun output : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × (History × code.Path)) =>
      output.mapClassical (fun entry => recoveredRead base noQuantum N observed entry.1)) executed
  refine observedActual.trans ((ExecutionState.executionState_mapClassical_comp state update
    (fun entry => recoveredRead base noQuantum N observed entry.1)).trans ?_)
  apply ExecutionState.mapClassical_eq_of_support
  intro entry positive
  let sample := SourceRecovery.decodeSource (entry.1.read (sourceRead base noQuantum N))
  have original := Recovery.sampled_parameter base noQuantum N input state normalized
    sourceLaw entry positive
  have relation := LatticeFixedBatchRecoveryMachine.runtimeInto_correct (model := model N)
    input sample live parameter terminals destination entry.1 (admitted entry positive) ⟨original⟩
  let after := (step entry.1).1
  have resultRead : after.read (.storage destination.toCStorageRef) =
      LatticeFixedBatchRecoveryMachine.batchValue sample terminals entry.1 :=
    relation.output
  have expectedRead : LatticeFixedBatchRecoveryMachine.batchValue sample terminals entry.1 =
      SourceRecovery.packedValue (entry.1.read (sourceRead base noQuantum N)) :=
    (Recovery.packed_read base noQuantum N entry.1).symm
  have caller : after.read observed = entry.1.read observed :=
    relation.callerFrame observed factorFree
  have result : after.read (.storage destination.toCStorageRef) =
      SourceRecovery.packedValue (entry.1.read (sourceRead base noQuantum N)) :=
    resultRead.trans expectedRead
  change (after.read observed, after.read (.storage destination.toCStorageRef)) =
    (entry.1.read observed, SourceRecovery.packedValue (entry.1.read (sourceRead base noQuantum N)))
  rw [caller, result]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
