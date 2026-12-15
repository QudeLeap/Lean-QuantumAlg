/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Setup.Reference

/-!
# Actual setup and first full physical zero

The retained borrowed-modulus source is followed by the original sixteen
slots, one real zero bank and the fixed working cells. Every original
caller observation keeps its uniform source weights through those allocations.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

/-- The complete setup establishes the zero seed for the original quantum bank
for every input store and external reference. -/
lemma batchSetup_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Batch.context base noQuantum N).quantumLayout.zeroLabel
      ((batchSetup base noQuantum N modulus).execute (sourceEnvironment input)
        Reference state) := by
  apply BasisSeeded.seq (environment := (sourceEnvironment input))
    (batchSource base N modulus)
    ((Native.Batch.Slots.allocate (model := model N) (sourceContext base N) N).seq
      ((Declared.prepare (storageContext base N) (storage_empty base noQuantum N) N).seq
        (Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N)))
  apply BasisSeeded.seq (environment := (sourceEnvironment input))
    (Native.Batch.Slots.allocate (model := model N) (sourceContext base N) N)
    ((Declared.prepare (storageContext base N) (storage_empty base noQuantum N) N).seq
      (Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N))
  apply BasisSeeded.seq (environment := (sourceEnvironment input))
    (Declared.prepare (storageContext base N) (storage_empty base noQuantum N) N)
    (Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N)
  exact Declared.initial_seeded (environment := sourceEnvironment input) (storageContext base N)
    (storage_empty base noQuantum N) N _

/-- The actual setup draws its source jointly with every original caller read
and preserves each external-reference matrix coefficient. -/
lemma batchSetup_input_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : shape.Value → (ParameterShape N).Value →
      (CShape.bits (residueSamplingBits N)).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum ((batchSetup base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read (callerInput base noQuantum N observed))
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read (.storage (sourceRef base noQuantum N).toCStorageRef))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ value : Fin (2 ^ residueSamplingBits N),
          (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
            weight (entry.1.read observed) (parameterValue input value)
              (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value)))
        left right := by
  let sampled := batchSource base N modulus
  let storage := Native.Batch.Slots.allocate
    (model := model N) (sourceContext base N) N
  let initialized := (Declared.prepare (storageContext base N)
    (storage_empty base noQuantum N) N).seq
      (Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N)
  let originalRead : CInputRef (sourceContext base N)
      (.product shape (.product (ParameterShape N) (.bits (residueSamplingBits N)))) :=
    .product (ShorStyle.Canonical.Sampler.Retained.liftInput (N := N) observed)
      (.product
        (.storage (ShorStyle.Canonical.Sampler.Retained.parameterRef base N).toCStorageRef)
        (.storage (ShorStyle.Canonical.Sampler.Retained.sampleRef base N).toCStorageRef))
  let oldRead := fixedInput base N originalRead
  let readWeight := fun value :
      (CShape.product shape (.product (ParameterShape N) (.bits (residueSamplingBits N)))).Value =>
    weight value.first value.second.first value.second.second
  let initialState := storage.execute (sourceEnvironment input) Reference (sampled.execute
    (sourceEnvironment input) Reference state)
  let finalRead : CInputRef (Batch.context base noQuantum N)
      (.product shape (.product (ParameterShape N) (.bits (residueSamplingBits N)))) :=
    .product (callerInput base noQuantum N observed)
      (.product (.storage (parameterRef base noQuantum N).toCStorageRef)
        (.storage (sourceRef base noQuantum N).toCStorageRef))
  let observe := fun store : Store (Batch.context base noQuantum N) =>
    readWeight (store.read finalRead)
  have lifted : Native.liftInput (storageContext base N)
      (storage_empty base noQuantum N) N oldRead = finalRead := by
    let oldCaller := ShorStyle.Canonical.Sampler.Retained.liftInput (N := N) observed
    let oldParameter := ShorStyle.Canonical.Sampler.Retained.parameterRef base N
    let oldSource := ShorStyle.Canonical.Sampler.Retained.sampleRef base N
    have fixedPair := (Declared.Batch.fixedInput_product base N
      (.storage oldParameter.toCStorageRef) (.storage oldSource.toCStorageRef)).trans
        (congrArg₂ CInputRef.product (Declared.Batch.fixedInput_storage base N oldParameter)
          (Declared.Batch.fixedInput_storage base N oldSource))
    have fixedTriple := (Declared.Batch.fixedInput_product base N oldCaller
      (.product (.storage oldParameter.toCStorageRef)
        (.storage oldSource.toCStorageRef))).trans
          (congrArg (CInputRef.product (fixedInput base N oldCaller)) fixedPair)
    have firstLift := congrArg
      (Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N) fixedTriple
    have secondLift := Declared.Batch.lifted_product base noQuantum N
      (fixedInput base N oldCaller)
      (.product (.storage (Native.Batch.Slots.liftWrite N oldParameter).toCStorageRef)
        (.storage (Native.Batch.Slots.liftWrite N oldSource).toCStorageRef))
    have pairLift := (Declared.Batch.lifted_product base noQuantum N
      (.storage (Native.Batch.Slots.liftWrite N oldParameter).toCStorageRef)
      (.storage (Native.Batch.Slots.liftWrite N oldSource).toCStorageRef)).trans
        (congrArg₂ CInputRef.product
          (underBank_read base noQuantum N (Native.Batch.Slots.liftWrite N oldParameter))
          (underBank_read base noQuantum N (Native.Batch.Slots.liftWrite N oldSource)))
    exact firstLift.trans (secondLift.trans
      (congrArg (CInputRef.product (callerInput base noQuantum N observed)) pairLift))
  have aligned := congrArg
    (fun read : CInputRef (Batch.context base noQuantum N)
        (.product shape (.product (ParameterShape N) (.bits (residueSamplingBits N)))) =>
      ExecutionState.referenceFiberSum (initialized.execute (sourceEnvironment input) Reference
        initialState)
        (fun entry _ => readWeight (entry.1.read read)) left right) lifted
  have beforeBank := (Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment
    input))
    (Declared.prepare (storageContext base N) (storage_empty base noQuantum N) N)
    (Declared.allocate (storageContext base N) (storage_empty base noQuantum N) N)
    initialState (fun store => readWeight (store.read
      (Native.liftInput (storageContext base N) (storage_empty base noQuantum N) N oldRead)))
    left right).trans
      (Declared.Batch.initialized_input_reference base noQuantum N input oldRead initialState
        readWeight left right)
  have beforeSlots := Declared.Batch.fixedInput_reference base N input originalRead
    (sampled.execute (sourceEnvironment input) Reference state) readWeight left right
  have original := batchSource_input_reference base N modulus input
    observed state admitted weight left right
  exact (Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment input))
    sampled (storage.seq initialized)
    state observe left right).trans
      ((Circuit.referenceFiberSum_execute_seq (environment := (sourceEnvironment input))
        storage initialized
        (sampled.execute (sourceEnvironment input) Reference state) observe left right).trans
          (aligned.symm.trans (beforeBank.trans (beforeSlots.trans original))))

/-- After actual setup the modulus and drawn parameter admit every positive first sample. -/
lemma batchSetup_admitted {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    ∀ entry, 0 < (((batchSetup base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1 := by
  classical
  let weight := fun (word : (CShape.unsignedWord (arithmeticBits N + 1)).Value)
    (parameter : (ParameterShape N).Value) (_ : (CShape.bits (residueSamplingBits N)).Value) =>
      if word.toNat = N ∧ (∃ draw, parameter = parameterValue input draw) then (0 : ℂ) else 1
  let next := (batchSetup base noQuantum N modulus).execute (sourceEnvironment input)
    Reference state
  refine ExecutionState.supported_of_reference_zero next
    (fun entry => batchAdmitted base noQuantum N modulus input entry.1) ?_
  intro left right
  have law := batchSetup_input_reference base noQuantum N modulus input modulus state admitted
    weight left right
  refine Eq.trans ?_ (law.trans ?_)
  · apply congrArg (fun observe => ExecutionState.referenceFiberSum next observe left right)
    funext entry _
    simp only [batchAdmitted_values, weight, bankModulus, retainedParameter]
  · refine Eq.trans (ExecutionState.referenceFiberSum_congr_on_positive state _ (fun _ _ => 0)
      ?_ left right) ?_
    · intro entry positive _
      apply Finset.sum_eq_zero
      intro value _
      have legal : (entry.1.read modulus).toNat = N ∧
          ∃ draw, parameterValue input value = parameterValue input draw :=
        ⟨admitted entry positive, ⟨value, rfl⟩⟩
      simp only [weight, legal, true_and, ite_true, mul_zero]
    · simp only [ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
