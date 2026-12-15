/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Moments

/-! # Compose actual chronological reference laws on three independently typed states -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (input : Input N)

private def JointHeadLaw {Reference : Register} {Before After : Type}
    [Fintype Before] [Fintype After]
    (index : Fin 16)
    (state : State (Batch.context base noQuantum N) Reference Before)
    (advanced : State (Batch.context base noQuantum N) Reference After) : Prop :=
  ∀ {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
    (_measuredSeparate : ∀ position : Fin (measurementBits N),
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (_workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (_slotSeparate : (terminalRef base noQuantum N index).key ∉ observed.storageKeys)
    (weight : shape.Value → ℂ) (outcome : Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index),
    ExecutionState.referenceFiberSum
      advanced
      (fun entry _ => weight (entry.1.read observed) *
        (if entry.1.read (.storage (terminalRef base noQuantum N index).toCStorageRef) =
          CShape.Value.bits outcome then 1 else 0)) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight (entry.1.read observed) *
        Declared.sourceWeight N input
          (entry.1.read (Native.liftInput (storageContext base N)
            (storage_empty base noQuantum N) N (parameter base N))) outcome)
      leftRef rightRef

private def JointTailLaw {Reference : Register} {Before After : Type}
    [Fintype Before] [Fintype After] (count : Nat) (indices : Fin count → Fin 16)
    (state : State (Batch.context base noQuantum N) Reference Before)
    (finished : State (Batch.context base noQuantum N) Reference After) : Prop :=
    ∀
      {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
      (_measuredSeparate : ∀ position,
        (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
          observed.storageKeys)
      (_workingSeparate :
        (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
          observed.storageKeys)
      (_slotSeparate : ∀ index,
        (terminalRef base noQuantum N (indices index)).key ∉ observed.storageKeys)
      (weight : (ParameterShape N).Value → shape.Value → ℂ)
      (outcomes : Fin count → Fin (measurementBits N) → Bool)
      (leftRef rightRef : Reference.Index),
      ExecutionState.referenceFiberSum
        finished
        (fun entry _ => weight
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (entry.1.read observed) *
          terminalIndicator base noQuantum N count indices outcomes entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) * conditionalProduct N input count outcomes
          (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef)))
        leftRef rightRef

private lemma terminalIndicator_succ (count : Nat) (indices : Fin (count + 1) → Fin 16)
    (outcomes : Fin (count + 1) → Fin (measurementBits N) → Bool)
    (store : Store (Batch.context base noQuantum N)) :
    terminalIndicator base noQuantum N (count + 1) indices outcomes store =
      (if store.read (.storage (terminalRef base noQuantum N (indices 0)).toCStorageRef) =
        CShape.Value.bits (outcomes 0) then 1 else 0) *
        terminalIndicator base noQuantum N count (fun index => indices index.succ)
          (fun index => outcomes index.succ) store := by
  unfold terminalIndicator
  exact Fin.prod_univ_succ _

private lemma appendObservationWeight (count : Nat) (indices : Fin (count + 1) → Fin 16)
    (outcomes : Fin (count + 1) → Fin (measurementBits N) → Bool) {shape : CShape}
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (weight : (ParameterShape N).Value → shape.Value → ℂ)
    (store : Store (Batch.context base noQuantum N)) :
    weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (store.read observed) * terminalIndicator base noQuantum N (count + 1)
          indices outcomes store =
      (weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (store.read observed) *
          (if store.read (.storage (terminalRef base noQuantum N (indices 0)).toCStorageRef) =
            CShape.Value.bits (outcomes 0) then 1 else 0)) *
        terminalIndicator base noQuantum N count (fun index => indices index.succ)
          (fun index => outcomes index.succ) store := by
  rw [terminalIndicator_succ base noQuantum N]
  exact (mul_assoc _ _ _).symm

private lemma prepend_observed_reference (count : Nat)
    (indices : Fin (count + 1) → Fin 16) (distinct : Function.Injective indices)
    {shape : CShape} (observed : CInputRef (Batch.context base noQuantum N) shape)
    (measuredSeparate : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        observed.storageKeys)
    (workingSeparate :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        observed.storageKeys)
    (slotSeparate : ∀ index,
      (terminalRef base noQuantum N (indices index)).key ∉ observed.storageKeys)
    {Reference : Register} {Before After Finished : Type}
    [Fintype Before] [Fintype After] [Fintype Finished]
    (state : State (Batch.context base noQuantum N) Reference Before)
    (advanced : State (Batch.context base noQuantum N) Reference After)
    (finished : State (Batch.context base noQuantum N) Reference Finished)
    (firstLaw : JointHeadLaw base noQuantum N input (indices 0) state advanced)
    (tailLaw : JointTailLaw base noQuantum N input count
      (fun index => indices index.succ) advanced finished)
    (weight : (ParameterShape N).Value → shape.Value → ℂ)
    (outcomes : Fin (count + 1) → Fin (measurementBits N) → Bool)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      finished
      (fun entry _ => weight
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read observed) *
        terminalIndicator base noQuantum N (count + 1) indices outcomes entry.1)
      leftRef rightRef =
    ExecutionState.referenceFiberSum state (fun entry _ => weight
      (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (entry.1.read observed) * conditionalProduct N input (count + 1) outcomes
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef)))
        leftRef rightRef := by
  let head := terminalRef base noQuantum N (indices 0)
  let joint : CInputRef (Batch.context base noQuantum N)
      (.product shape (.bits (measurementBits N))) :=
    .product observed (.storage head.toCStorageRef)
  let headIndicator := fun value : (CShape.bits (measurementBits N)).Value =>
    if value = CShape.Value.bits (outcomes 0) then (1 : ℂ) else 0
  let tailWeight := fun parameter : (ParameterShape N).Value =>
    fun old : (CShape.product shape (.bits (measurementBits N))).Value =>
      weight parameter old.first * headIndicator old.second
  have tailMeasured : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        joint.storageKeys := by
    intro position present
    exact (List.mem_append.mp present).elim (measuredSeparate position)
      (terminal_measured_separate base noQuantum N position (indices 0))
  have tailWorking :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        joint.storageKeys := by
    intro present
    exact (List.mem_append.mp present).elim workingSeparate
      (terminal_working_separate base noQuantum N (indices 0))
  have tailSlots : ∀ index : Fin count,
      (terminalRef base noQuantum N (indices index.succ)).key ∉ joint.storageKeys := by
    intro index present
    rcases List.mem_append.mp present with original | headKey
    · exact slotSeparate index.succ original
    · have same := terminal_keys base noQuantum N
        (List.mem_singleton.mp headKey)
      have impossible := congrArg Fin.val (distinct same)
      simp only [Fin.val_succ, Fin.val_zero] at impossible
      omega
  have tailObserved := tailLaw joint tailMeasured tailWorking tailSlots tailWeight
    (fun index => outcomes index.succ) leftRef rightRef
  let finalWeight := fun store : Store (Batch.context base noQuantum N) =>
    weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read observed) *
      terminalIndicator base noQuantum N (count + 1) indices outcomes store
  let expandedWeight (store : Store (Batch.context base noQuantum N)) : ℂ :=
    tailWeight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read joint) * terminalIndicator base noQuantum N count
        (fun index => indices index.succ) (fun index => outcomes index.succ) store
  have weightEq (store : Store (Batch.context base noQuantum N)) :
      finalWeight store = expandedWeight store :=
    appendObservationWeight base noQuantum N count indices outcomes observed weight store
  have aligned := reference_congr base noQuantum N finished
    finalWeight expandedWeight weightEq leftRef rightRef
  let firstWeight := fun old : (CShape.product (ParameterShape N) shape).Value =>
    weight old.first old.second *
      conditionalProduct N input count (fun index => outcomes index.succ) old.first
  let parameterRead : CInputRef (Batch.context base noQuantum N) (ParameterShape N) :=
    .storage (parameterRef base noQuantum N).toCStorageRef
  have firstMeasured : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        (CInputRef.product parameterRead observed).storageKeys := by
    intro position present
    exact (List.mem_append.mp present).elim
      (parameter_measured_separate base noQuantum N position) (measuredSeparate position)
  have firstWorking :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        (CInputRef.product parameterRead observed).storageKeys := by
    intro present
    exact (List.mem_append.mp present).elim
      (parameter_working_separate base noQuantum N) workingSeparate
  have firstSlot : (terminalRef base noQuantum N (indices 0)).key ∉
      (CInputRef.product parameterRead observed).storageKeys := by
    intro present
    exact (List.mem_append.mp present).elim
      (fun member => terminal_parameter_ne base noQuantum N (indices 0)
        (List.mem_singleton.mp member)) (slotSeparate 0)
  have firstObserved := firstLaw (.product parameterRead observed) firstMeasured firstWorking
    firstSlot firstWeight (outcomes 0) leftRef rightRef
  let leftWeight (store : Store (Batch.context base noQuantum N)) : ℂ :=
    tailWeight (store.read parameterRead) (store.read joint) *
      conditionalProduct N input count (fun index => outcomes index.succ)
        (store.read parameterRead)
  let rightWeight (store : Store (Batch.context base noQuantum N)) : ℂ :=
    firstWeight (store.read (.product parameterRead observed)) *
      headIndicator (store.read (.storage head.toCStorageRef))
  have weightSwap (store : Store (Batch.context base noQuantum N)) :
      leftWeight store = rightWeight store := by
    dsimp only [leftWeight, rightWeight, tailWeight, firstWeight, joint, Store.read]
    exact mul_right_comm _ _ _
  have reordered := reference_congr base noQuantum N advanced
    leftWeight rightWeight weightSwap leftRef rightRef
  have combined := reference_congr base noQuantum N state
    (fun store => firstWeight (store.read (.product parameterRead observed)) *
      Declared.sourceWeight N input
        (store.read (Native.liftInput (storageContext base N)
          (storage_empty base noQuantum N) N (parameter base N))) (outcomes 0))
    (fun store => weight (store.read parameterRead) (store.read observed) *
      conditionalProduct N input (count + 1) outcomes
        (store.read parameterRead)) (fun store => by
    exact conditionalProduct_read_step base noQuantum N input observed weight
      count outcomes store) leftRef rightRef
  exact aligned.trans (tailObserved.trans (reordered.trans (firstObserved.trans combined)))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
