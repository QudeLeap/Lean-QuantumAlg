/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery.Read
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Source.Admission

/-!
# Joint factor and original caller law of the actual native batches

The identical source distribution is pushed through the original deterministic
factor recovery on the same paid record. The input proof certifies the legal
positive borrowed Stores used by the recovery law.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma recovery_caller_reference
    {origin : RuntimeCtx .quantum}
    (sampler : Circuit (model N) origin (Batch.context base noQuantum N))
    {shape : CShape} (original : CInputRef origin shape)
    (retained : CInputRef (Batch.context base noQuantum N) shape)
    (factorFree : (Batch.factorRef base noQuantum N).key ∉ retained.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State origin Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (sourceLaw : (((sampler.execute (sourceEnvironment input) Reference state).toPMF
      ((sampler.execute_mass (sourceEnvironment input) Reference state).trans normalized)).map
        (fun entry => entry.1.read (Batch.sourceRead base noQuantum N))) =
      Batch.sourceDistribution input)
    (modulusValid : ∀ entry, 0 < ((sampler.execute (sourceEnvironment input)
      Reference state).block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N)
    (jointLaw : ∀ (jointWeight : shape.Value → (Batch.resultShape N).Value → ℂ)
      (left right : Reference.Index),
      ExecutionState.referenceFiberSum (sampler.execute (sourceEnvironment input) Reference state)
        (fun entry _ => jointWeight (entry.1.read retained)
          (entry.1.read (Batch.sourceRead base noQuantum N))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ output : (Batch.resultShape N).Value,
          ((Batch.sourceDistribution input output).toReal : ℂ) *
            jointWeight (entry.1.read original) output) left right)
    (weight : shape.Value → (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((sampler.seq (batchRecover base noQuantum N modulus)).execute (sourceEnvironment input)
        Reference state)
      (fun entry _ => weight (entry.1.read retained)
        (entry.1.read (.storage (Batch.factorRef base noQuantum N).toCStorageRef)))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (entry.1.read original) (Batch.SourceRecovery.packedValue output))
      left right := by
  let before := sampler.execute (sourceEnvironment input) Reference state
  have normalizedBefore := (sampler.execute_mass (sourceEnvironment input) Reference
    state).trans normalized
  have recovered := batchRecover_joint_read base noQuantum N modulus input
    retained factorFree before normalizedBefore sourceLaw modulusValid
  have mapped := congrArg
    (fun result : ExecutionState
        (shape.Value × (LatticeBatchRecoveryOutput.OutputShape N).Value)
        (Register.prod (Batch.context base noQuantum N).register Reference) =>
      ExecutionState.referenceFiberSum result
        (fun entry _ => weight entry.1 entry.2) left right) recovered
  have recoveryLaw :
      ExecutionState.referenceFiberSum
        ((batchRecover base noQuantum N modulus).execute (sourceEnvironment input) Reference before)
        (fun entry _ => weight (entry.1.read retained)
          (entry.1.read (.storage (Batch.factorRef base noQuantum N).toCStorageRef)))
        left right =
      ExecutionState.referenceFiberSum before
        (fun entry _ => weight (entry.1.read retained)
          (Batch.SourceRecovery.packedValue
            (entry.1.read (Batch.sourceRead base noQuantum N))))
        left right := by
    simpa only [ExecutionState.referenceFiberSum_mapClassical, recoveredRead] using mapped
  exact (Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment input))
    sampler (batchRecover base noQuantum N modulus)
    state (fun store => weight (store.read retained)
      (store.read (.storage (Batch.factorRef base noQuantum N).toCStorageRef)))
    left right).trans (recoveryLaw.trans
      (jointLaw (fun old source => weight old (Batch.SourceRecovery.packedValue source))
        left right))

/-- The first paid batch and recovery retain the original caller value jointly
with the optional factor in every reference matrix entry. -/
lemma initialBatch_caller_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : shape.Value → (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((initialBatch base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (Batch.callerInput base noQuantum N observed))
        (entry.1.read (.storage (Batch.factorRef base noQuantum N).toCStorageRef)))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (entry.1.read observed) (Batch.SourceRecovery.packedValue output))
      left right := by
  obtain ⟨sourceLaw, modulusValid⟩ :=
    initialSampleBatch_sourceLaw base noQuantum N modulus input state normalized admitted
  exact recovery_caller_reference base noQuantum N modulus input
    (initialSampleBatch base noQuantum N modulus) observed
    (Batch.callerInput base noQuantum N observed)
    (Batch.caller_factor_separated base noQuantum N observed)
    state normalized sourceLaw modulusValid
    (initialSampleBatch_caller_weighted_reference base noQuantum N modulus input observed state
      admitted) weight left right

/-- Every later redraw, paid reuse and recovery retains the original caller
value jointly with the new optional factor and external reference. -/
lemma reusedBatch_caller_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N)
    (weight : shape.Value → (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((reusedBatch base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (Batch.callerInput base noQuantum N observed))
        (entry.1.read (.storage (Batch.factorRef base noQuantum N).toCStorageRef)))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (entry.1.read (Batch.callerInput base noQuantum N observed))
            (Batch.SourceRecovery.packedValue output))
      left right := by
  obtain ⟨sourceLaw, modulusValid⟩ :=
    laterSampleBatch_sourceLaw base noQuantum N modulus input state normalized admitted
  exact recovery_caller_reference base noQuantum N modulus input
    (laterSampleBatch base noQuantum N modulus)
    (Batch.callerInput base noQuantum N observed)
    (Batch.callerInput base noQuantum N observed)
    (Batch.caller_factor_separated base noQuantum N observed)
    state normalized sourceLaw modulusValid
    (laterSampleBatch_caller_weighted_reference base noQuantum N modulus input observed state
      admitted) weight left right
end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
