/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Sample
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Support
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Probability.Prepend

/-!
# Joint law of all sixteen actual borrowed-modulus observations

The original pullback of each terminal event uses the new fixed paid
sample. Every successor inherits the supported record of its actual
predecessor. The original conditional product retains its space, ordering,
outcomes, and caller-reference weight.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private def RangeReferenceLaw (count : Nat) : Prop :=
    ∀ (indices : Fin count → Fin 16) (_distinct : Function.Injective indices)
      {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
      (_measuredSeparate : ∀ position,
        (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
          observed.storageKeys)
      (_workingSeparate :
        (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
          observed.storageKeys)
      (_slotSeparate : ∀ index,
        (terminalRef base noQuantum N (indices index)).key ∉ observed.storageKeys)
      {Reference : Register} {History : Type} [Fintype History]
      (state : State (Batch.context base noQuantum N) Reference
        ((model N).HiddenState × History))
      (_supported : ∀ entry, 0 < (state.block entry).mass →
        batchAdmitted base noQuantum N modulus input entry.1)
      (weight : (ParameterShape N).Value → shape.Value → ℂ)
      (outcomes : Fin count → Fin (measurementBits N) → Bool)
      (leftRef rightRef : Reference.Index),
      ExecutionState.referenceFiberSum
        ((Circuit.forRange count (fun index =>
          batchReusedSample base noQuantum N modulus (indices index))).execute
            (sourceEnvironment input) Reference state)
        (fun entry _ => weight
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (entry.1.read observed) *
          terminalIndicator base noQuantum N count indices outcomes entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) * conditionalProduct N input count outcomes
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef)))
        leftRef rightRef

private lemma range_reference (count : Nat) : RangeReferenceLaw base noQuantum N modulus
    input count := by
  induction count with
  | zero =>
      intro indices _distinct shape observed _measuredSeparate _workingSeparate
        _slotSeparate Reference History _ state _supported weight outcomes leftRef rightRef
      have executed := Circuit.execute_id_mapClassical (environment := (sourceEnvironment
        input)) (allowAllocation := true)
        (model := model N) Reference state
      have mapped := congrArg
        (fun output : State (Batch.context base noQuantum N) Reference
          ((model N).HiddenState × (History × Unit)) =>
          ExecutionState.referenceFiberSum output
            (fun entry _ => weight
              (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
              (entry.1.read observed)) leftRef rightRef) executed
      have transported := mapped.trans (ExecutionState.referenceFiberSum_mapClassical
        state (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))
          _ leftRef rightRef)
      simp only [terminalIndicator, conditionalProduct, Fin.prod_univ_zero, mul_one]
      convert transported using 1
      rfl
  | succ count ih =>
    intro indices distinct shape observed measuredSeparate workingSeparate slotSeparate
      Reference History _ state supported weight outcomes leftRef rightRef
    let first := batchReusedSample base noQuantum N modulus (indices 0)
    let advanced := first.execute (sourceEnvironment input) Reference state
    let nextIndices := fun index : Fin count => indices index.succ
    let rest := Circuit.forRange count fun index =>
      batchReusedSample base noQuantum N modulus (nextIndices index)
    let finished := rest.execute (sourceEnvironment input) Reference advanced
    have admitted := batchReusedSample_admitted base noQuantum N modulus input
      (indices 0) state supported
    have sameHead : JointHeadLaw base noQuantum N input (indices 0) state advanced := by
      intro _ seen separatedMeasure separatedWorking separatedSlot
      exact batchReusedSample_joint_reference base noQuantum N modulus input
        (indices 0) seen separatedMeasure separatedWorking separatedSlot state supported
    have nextDistinct : Function.Injective nextIndices :=
      fun _ _ same => Fin.succ_injective _ (distinct same)
    have sameTail : JointTailLaw base noQuantum N input count nextIndices advanced finished := by
      intro _ seen separatedMeasure separatedWorking separatedSlots
      exact ih nextIndices nextDistinct seen separatedMeasure separatedWorking separatedSlots
        advanced admitted
    let finalWeight (store : Store (Batch.context base noQuantum N)) : ℂ :=
      weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (store.read observed) *
          terminalIndicator base noQuantum N (count + 1) indices outcomes store
    have joined := prepend_observed_reference base noQuantum N input count indices distinct
      observed measuredSeparate workingSeparate slotSeparate state advanced finished
      sameHead sameTail weight outcomes leftRef rightRef
    exact (Circuit.referenceFiberSum_execute_seq (environment := sourceEnvironment input)
      first rest state finalWeight leftRef rightRef).trans joined

/-- Sixteen paid same-bank stages retain any separated old read jointly with
their physical outcomes and their one actual retained parameter. -/
lemma storedReusedTerminals_frame_reference
    {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
    (measuredSeparate : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (slotsSeparate : ∀ index, (terminalRef base noQuantum N index).key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1)
    (weight : (ParameterShape N).Value → shape.Value → ℂ)
    (outcomes : Fin 16 → Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((laterObservations base noQuantum N modulus).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) *
        terminalIndicator base noQuantum N 16 id outcomes entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) *
        ∏ index : Fin 16, Declared.sourceWeight N input
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (outcomes index)) leftRef rightRef := by
  exact range_reference base noQuantum N modulus input 16 id Function.injective_id observed
    measuredSeparate workingSeparate slotsSeparate state supported weight outcomes leftRef rightRef

/-- The original source read is a specialization of the paid reuse frame law. -/
lemma storedReusedTerminals_reference
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1)
    (weight : (ParameterShape N).Value → (CShape.bits (residueSamplingBits N)).Value → ℂ)
    (outcomes : Fin 16 → Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((laterObservations base noQuantum N modulus).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read (.storage (sourceRef base noQuantum N).toCStorageRef)) *
        terminalIndicator base noQuantum N 16 id outcomes entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read (.storage (sourceRef base noQuantum N).toCStorageRef)) *
        ∏ index : Fin 16, Declared.sourceWeight N input
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (outcomes index)) leftRef rightRef :=
  storedReusedTerminals_frame_reference base noQuantum N modulus input
    (.storage (sourceRef base noQuantum N).toCStorageRef)
    (source_measured_separate base noQuantum N)
    (source_working_separate base noQuantum N)
    (fun index member => terminal_source_ne base noQuantum N index
      (List.mem_singleton.mp member))
    state supported weight outcomes leftRef rightRef


private def FirstTerminalsFrameReferenceStatement : Prop :=
  ∀ (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (input : Input N)
    {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
    (_measuredSeparate : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (_workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (_slotSeparate : ∀ index, (terminalRef base noQuantum N index).key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (_supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1)
    (_seeded : BasisSeeded.Holds (Batch.context base noQuantum N).quantumLayout.zeroLabel state)
    (weight : (ParameterShape N).Value → shape.Value → ℂ)
    (outcomes : Fin 16 → Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index),
    ExecutionState.referenceFiberSum
      ((initialObservations base noQuantum N modulus).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) *
        terminalIndicator base noQuantum N 16 id outcomes entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) *
        ∏ index : Fin 16, Declared.sourceWeight N input
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (outcomes index)) leftRef rightRef

/-- The first prepared member and fifteen paid successors retain the full joint Born weights. -/
lemma storedFirstTerminals_frame_reference : FirstTerminalsFrameReferenceStatement := by
  unfold FirstTerminalsFrameReferenceStatement
  intro base noQuantum N modulus input shape observed measuredSeparate workingSeparate slotSeparate
    Reference History _ state supported seeded weight outcomes leftRef rightRef
  let first := batchFirstSample base noQuantum N modulus
  let advanced := first.execute (sourceEnvironment input) Reference state
  let indices : Fin 16 → Fin 16 := id
  let nextIndices := fun index : Fin 15 => indices index.succ
  let rest := Circuit.forRange 15 fun index =>
    batchReusedSample base noQuantum N modulus (nextIndices index)
  let finished := rest.execute (sourceEnvironment input) Reference advanced
  have admitted := batchFirstSample_admitted base noQuantum N modulus input state supported
  have sameHead : JointHeadLaw base noQuantum N input (indices 0) state advanced := by
    intro _ seen separatedMeasure separatedWorking separatedSlot observedWeight outcome leftRef
      rightRef
    have fresh := batchBody_copy_joint_reference base noQuantum N modulus input
      (indices 0) seen separatedMeasure separatedWorking separatedSlot state supported seeded
      observedWeight outcome leftRef rightRef
    have initial := BasisSeeded.referenceFiberSum_seed
      (Batch.context base noQuantum N).quantumLayout.zeroLabel state seeded
      (fun store => observedWeight (store.read seen) *
        Declared.sourceWeight N input
          (store.read (Native.liftInput (storageContext base N)
            (storage_empty base noQuantum N) N (parameter base N))) outcome)
      leftRef rightRef
    exact fresh.trans initial.symm
  have nextDistinct : Function.Injective nextIndices :=
    fun _ _ same => Fin.succ_injective _ same
  have sameTail : JointTailLaw base noQuantum N input 15 nextIndices advanced finished := by
    intro _ seen separatedMeasure separatedWorking separatedSlots
    exact range_reference base noQuantum N modulus input 15 nextIndices nextDistinct seen
      separatedMeasure separatedWorking separatedSlots advanced admitted
  let finalWeight (store : Store (Batch.context base noQuantum N)) : ℂ :=
    weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read observed) * terminalIndicator base noQuantum N 16 indices outcomes store
  have joined := prepend_observed_reference base noQuantum N input 15 indices Function.injective_id
    observed measuredSeparate workingSeparate slotSeparate state advanced finished
    sameHead sameTail weight outcomes leftRef rightRef
  exact (Circuit.referenceFiberSum_execute_seq (environment := sourceEnvironment input)
    first rest state finalWeight leftRef rightRef).trans joined

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
