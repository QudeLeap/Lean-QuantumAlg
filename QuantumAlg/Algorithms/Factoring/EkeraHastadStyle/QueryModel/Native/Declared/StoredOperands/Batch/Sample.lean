/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Reuse
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Sample.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Frame

/-!
# Actual copied sample on the borrowed-modulus batch

The original carried reference weight passes through the fixed paid stage
on supported Stores, then the same terminal measurement, packing and copy.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N)

/-- The prepared, selected, measured, packed and copied sample has its
conditional Born law jointly with any separated earlier structural read. -/
lemma batchBody_copy_joint_reference {shape : CShape} (index : Fin 16)
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (measuredSeparate : ∀ position : Fin (measurementBits N),
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (slotSeparate : (terminalRef base noQuantum N index).key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1)
    (seeded : BasisSeeded.Holds (Batch.context base noQuantum N).quantumLayout.zeroLabel state)
    (weight : shape.Value → ℂ) (outcome : Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      (((sampleBody (storageContext base N) (storage_empty base noQuantum N)
        N (storageModulus base N modulus) (parameter base N)).seq
          (copy base noQuantum N index)).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read observed) *
        (if entry.1.read (.storage (terminalRef base noQuantum N index).toCStorageRef) =
          CShape.Value.bits outcome then 1 else 0)) leftRef rightRef =
    ∑ original : Store (Batch.context base noQuantum N),
      (weight (original.read observed) *
        (((ShortDLP.measurement (Native.parameters N)).outcomePMF
          (ShortDLP.BornProbability.evolvedState (Native.encoding input)
            (parameterUnit (original.read
              (Native.liftInput (storageContext base N)
                (storage_empty base noQuantum N) N (parameter base N))))
            (parameterTarget (original.read
              (Native.liftInput (storageContext base N)
                (storage_empty base noQuantum N) N (parameter base N)))))
          outcome).toReal : ℂ)) *
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          ((Batch.context base noQuantum N).quantumLayout.zeroLabel, leftRef)
          ((Batch.context base noQuantum N).quantumLayout.zeroLabel, rightRef) := by
  let first := sampleBody (storageContext base N) (storage_empty base noQuantum N)
    N (storageModulus base N modulus) (parameter base N)
  let advanced := first.execute (sourceEnvironment input) Reference state
  let oldWeight := fun store : Store (Batch.context base noQuantum N) =>
    weight (store.read observed)
  let copied := fun store : Store (Batch.context base noQuantum N) =>
    oldWeight store * (if copiedValue base noQuantum N store = CShape.Value.bits outcome
      then 1 else 0)
  let working := fun store : Store (Batch.context base noQuantum N) =>
    oldWeight store * (if store.read
      (.storage (Native.resultRef (storageContext base N)
        (storage_empty base noQuantum N) N).toCStorageRef) =
      CShape.Value.bits outcome then 1 else 0)
  have sequence := Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment
    input)) first
    (copy base noQuantum N index) state
    (fun store => oldWeight store *
      (if store.read (.storage (terminalRef base noQuantum N index).toCStorageRef) =
        CShape.Value.bits outcome then 1 else 0)) leftRef rightRef
  have copiedLaw := copy_joint_reference (environment := sourceEnvironment input) base
    noQuantum N index observed
    slotSeparate advanced weight outcome leftRef rightRef
  have equalAfterBody := sampleBody_reference_congr (environment := sourceEnvironment input)
    (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N) copied working (by
      intro store basis
      let measured : Store (Batch.context base noQuantum N) :=
        Declared.measuredStore (storageContext base N)
          (storage_empty base noQuantum N) N store basis
      let packed : Store (Batch.context base noQuantum N) := measured.applyOp
        (Declared.packing (storageContext base N) (storage_empty base noQuantum N) N)
      change copied packed = working packed
      dsimp only [copied, working]
      exact congrArg (fun value : (CShape.bits (measurementBits N)).Value =>
        oldWeight packed * (if value = CShape.Value.bits outcome then 1 else 0))
          (copiedValue_packed_result base noQuantum N measured)) state leftRef rightRef
  have stable (store : Store (Batch.context base noQuantum N))
      (basis : (Batch.context base noQuantum N).register.Index) :
      oldWeight ((Declared.measuredStore (storageContext base N)
        (storage_empty base noQuantum N) N store basis).applyOp
          (Declared.packing (storageContext base N) (storage_empty base noQuantum N) N)) =
        oldWeight store :=
    congrArg weight (Declared.measured_packed_frame
      (storageContext base N) (storage_empty base noQuantum N) N observed
      measuredSeparate workingSeparate store basis)
  have born := sampleBody_outcome_weighted_reference
    (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) input (parameter base N) oldWeight stable state
    (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mpr
      (supported entry positive))
    seeded outcome leftRef rightRef
  exact sequence.trans (copiedLaw.trans (equalAfterBody.trans born))

/-- Every later paid reset and actual copied sample retains the old structural
read jointly with its new conditional Born outcome. -/
lemma batchReusedSample_joint_reference {shape : CShape} (index : Fin 16)
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (measuredSeparate : ∀ position : Fin (measurementBits N),
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (slotSeparate : (terminalRef base noQuantum N index).key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1)
    (weight : shape.Value → ℂ) (outcome : Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((batchReusedSample base noQuantum N modulus index).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read observed) *
        (if entry.1.read (.storage (terminalRef base noQuantum N index).toCStorageRef) =
          CShape.Value.bits outcome then 1 else 0)) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight (entry.1.read observed) *
        Declared.sourceWeight N input
          (entry.1.read (Native.liftInput (storageContext base N)
            (storage_empty base noQuantum N) N (parameter base N))) outcome)
      leftRef rightRef := by
  let first := reusedCode (storageContext base N) (storage_empty base noQuantum N)
    N (storageModulus base N modulus) (parameter base N)
  let advanced := first.execute (sourceEnvironment input) Reference state
  let oldWeight := fun store : Store (Batch.context base noQuantum N) =>
    weight (store.read observed)
  let copied := fun store : Store (Batch.context base noQuantum N) =>
    oldWeight store * (if copiedValue base noQuantum N store = CShape.Value.bits outcome
      then 1 else 0)
  let working := fun store : Store (Batch.context base noQuantum N) =>
    oldWeight store * (if store.read
      (.storage (Native.resultRef (storageContext base N)
        (storage_empty base noQuantum N) N).toCStorageRef) =
      CShape.Value.bits outcome then 1 else 0)
  have sequence := Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment
    input)) first
    (copy base noQuantum N index) state
    (fun store => oldWeight store *
      (if store.read (.storage (terminalRef base noQuantum N index).toCStorageRef) =
        CShape.Value.bits outcome then 1 else 0)) leftRef rightRef
  have copiedLaw := copy_joint_reference (environment := sourceEnvironment input) base
    noQuantum N index observed
    slotSeparate advanced weight outcome leftRef rightRef
  have equalAfterReuse := reusedCode_reference_congr (environment := sourceEnvironment input)
    (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N) copied working (by
      intro store basis
      let measured : Store (Batch.context base noQuantum N) :=
        Declared.measuredStore (storageContext base N)
          (storage_empty base noQuantum N) N store basis
      let packed : Store (Batch.context base noQuantum N) := measured.applyOp
        (Declared.packing (storageContext base N) (storage_empty base noQuantum N) N)
      change copied packed = working packed
      dsimp only [copied, working]
      exact congrArg (fun value : (CShape.bits (measurementBits N)).Value =>
        oldWeight packed * (if value = CShape.Value.bits outcome then 1 else 0))
          (copiedValue_packed_result base noQuantum N measured)) state leftRef rightRef
  have stable (store : Store (Batch.context base noQuantum N))
      (basis : (Batch.context base noQuantum N).register.Index) :
      oldWeight ((Declared.measuredStore (storageContext base N)
        (storage_empty base noQuantum N) N store basis).applyOp
          (Declared.packing (storageContext base N) (storage_empty base noQuantum N) N)) =
        oldWeight store :=
    congrArg weight (Declared.measured_packed_frame
      (storageContext base N) (storage_empty base noQuantum N) N observed
      measuredSeparate workingSeparate store basis)
  have born := reusedCode_outcome_weighted_reference
    (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N) input oldWeight stable state
    (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mpr
      (supported entry positive))
    outcome leftRef rightRef
  exact sequence.trans (copiedLaw.trans (equalAfterReuse.trans born))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
