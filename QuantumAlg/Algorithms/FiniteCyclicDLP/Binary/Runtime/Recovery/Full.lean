/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Loop
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # The actual scoped recovery returns the legacy result on the paid prefix -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines
open OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma skip_nones {Word : Type} (amount : Nat) (previous : Option Word) :
    (List.replicate amount none).foldl FirstAccepted.retainFirst previous = previous := by
  induction amount with
  | zero => rfl
  | succ amount ih =>
    rw [List.replicate_succ, List.foldl_cons]
    cases previous <;> exact ih

private lemma paidFold_prefix {Word : Type} {capacity count : Nat}
    (within : count ≤ capacity) (value : Fin capacity → Option Word) (previous : Option Word) :
    (List.ofFn fun index : Fin capacity =>
      if index.val < count then value index else none).foldl
        FirstAccepted.retainFirst previous =
      (List.ofFn fun index : Fin count => value (Fin.castLE within index)).foldl
        FirstAccepted.retainFirst previous := by
  induction capacity generalizing count previous with
  | zero =>
    have empty : count = 0 := by omega
    subst count
    rfl
  | succ capacity ih =>
    cases count with
    | zero =>
      simp only [Nat.not_lt_zero, ite_false, List.ofFn_const]
      exact skip_nones _ _
    | succ count =>
      rw [List.ofFn_succ, List.ofFn_succ, List.foldl_cons, List.foldl_cons]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
      exact ih (Nat.le_of_succ_le_succ within) (fun index => value index.succ) _

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "t" => OrderPreparation.width source

private def ControlAside (reads : RetryReads ctx countWidth) {shape : CShape}
    (read : CInputRef ctx shape) : Prop :=
  reads.slot.key ∉ read.storageKeys ∧ reads.active.key ∉ read.storageKeys

/-- The actual recovery run gives the first verified result of the paid sample prefix. -/
lemma recover_originalRecord
    (spec : ModulusSpec t) (modulus : spec.modulus = source.order)
    (inputs : Inputs geom G ctx) (reads : RetryReads ctx countWidth)
    (samples : Fin capacity → CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (orderAside : ControlAside reads inputs.order)
    (generatorAside : ControlAside reads inputs.generator) (targetAside : ControlAside reads
      inputs.target)
    (sampleAside : ∀ slot, ControlAside reads (samples slot))
    (capacityFits : capacity ≤ 2 ^ countWidth) (quantum : (geom).oracleModel.Interpretation) :
    ∃ record : Store ctx × (m).HiddenState → (Store ctx × (m).HiddenState) ×
        (recover inputs reads capacity samples output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((m).HiddenState × History)),
        (recover inputs reads capacity samples output).execute
          (recoveryEnvironmentAt (G := G) quantum) Reference state =
          state.mapClassical (fun row =>
            let result := record (row.1, row.2.1)
            (result.1.1, (result.1.2, (row.2.2, result.2))))) ∧
      ∀ before : Store ctx × (m).HiddenState, ∀ count : Nat, ∀ within : count ≤ capacity,
        inputs.Matches before.1 source → (before.1.read reads.count).toNat = count →
        (record before).1.1.read (.storage output.toCStorageRef) =
          recoveryValue source spec count (fun index => before.1.read
            (samples (Fin.castLE within index))) := by
  let environment := recoveryEnvironmentAt (G := G) quantum
  let Post (before after : Store ctx) : Prop :=
    ∀ count : Nat, ∀ within : count ≤ capacity,
      inputs.Matches before source → (before.read reads.count).toNat = count →
      after.read (.storage output.toCStorageRef) =
        recoveryValue source spec count (fun index => before.read (samples
          (Fin.castLE within index)))
  unfold recover
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) _ _ _ Post
  intro inner cells distinct transport separated
  let selection := selectorRefs cells
  let active := liftRetryReads reads transport
  let given := liftInputs inputs transport
  let liftedSamples := fun slot => transport.liftInput (samples slot)
  let liftedOutput := transport.liftWrite output
  have nonalias : (selectorKeys selection).Nodup := (selectorKeys_cells cells).symm ▸
    cells.workspaceCells_distinct_keys_nodup distinct
  have fresh (key : StorageKey) (used : key ∈ selectorKeys selection) {shape : CShape}
      (read : CInputRef ctx shape) : key ∉ (transport.liftInput read).storageKeys :=
    cells.workspaceCells_transportSeparated_avoids_of_mem transport separated
      ((selectorKeys_cells cells) ▸ used) read
  have safe (key : StorageKey) (used : key ∈ selectorKeys selection) :
      key ≠ active.slot.key ∧ key ≠ active.active.key := by
    have slot := fresh key used (.storage reads.slot.toCStorageRef)
    have flag := fresh key used (.storage reads.active.toCStorageRef)
    simpa only [active, liftRetryReads, transport.liftWrite_key,
      transport.liftInput_storageKeys, CInputRef.storageKeys, List.mem_singleton] using
      And.intro slot flag
  have free {shape : CShape} (read : CInputRef ctx shape) (away : ControlAside reads read) :
      ∀ key ∈ recoveryKeys source active selection, key ∉ (transport.liftInput read).storageKeys
      := by
    intro key member
    have located := List.mem_cons.mp member
    rcases located with rfl | belongs
    · simpa only [active, liftRetryReads, transport.liftWrite_key,
        transport.liftInput_storageKeys] using away.1
    · rcases List.mem_cons.mp belongs with rfl | inSelector
      · simpa only [active, liftRetryReads, transport.liftWrite_key,
          transport.liftInput_storageKeys] using away.2
      · exact fresh key inSelector read
  have slotRecord (slot : Fin capacity) :=
    recoverSelectedSlot_original source given (liftedSamples slot) selection active slot.val
      (slot.isLt.trans_le capacityFits) nonalias safe spec modulus
      (free inputs.order orderAside) (free inputs.generator generatorAside)
      (free inputs.target targetAside) (free (samples slot) (sampleAside slot)) quantum
  let choose (slot : Fin capacity) := Classical.choose (slotRecord slot)
  let attempt := fun slot : Fin capacity => selectedSlot active slot.val
    (recoverSample given (liftedSamples slot) selection)
  let loop := selectedSampling active capacity Fin.val
    (fun slot => recoverSample given (liftedSamples slot) selection)
  let runLoop := Circuit.forRangeRecord capacity attempt choose
  let pack := BitWord.instruction (execution := m) (selectionPack selection liftedOutput)
  let packRecord := Circuit.preserveHiddenRecord (model := m)
    (BitWord.instructionStep (execution := m) (selectionPack selection liftedOutput))
  refine ⟨Circuit.sequenceRecord loop pack runLoop packRecord,
    Circuit.execute_sequenceRecord (environment := environment) loop pack runLoop packRecord
      (Circuit.execute_forRangeRecord (environment := environment) capacity attempt choose
        (fun slot => (Classical.choose_spec (slotRecord slot)).1))
      (fun Ref {_} _ state => (BitWord.bitWord_instruction_execute
        (environment := environment) (execution := m) (selectionPack selection liftedOutput)
        state).trans (ExecutionState.executionState_mapClassical_congr _ rfl)), ?_⟩
  intro before initialized count within admitted paid
  have original : transport.ReadsAs (transport.restrict before.1) before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have admittedInner : given.Matches before.1 source :=
    ⟨admitted.geometry_eq, (congrArg CShape.Value.toNat (original inputs.order)).trans
      admitted.order_eq, (original inputs.generator).trans admitted.generator_eq,
      (original inputs.target).trans admitted.target_eq⟩
  have countInner : (before.1.read active.count).toNat = count :=
    (congrArg CShape.Value.toNat (original reads.count)).trans paid
  have countAside : ControlAside reads reads.count := ⟨reads.slot_distinct, reads.active_distinct⟩
  have evaluated := (recoverLoop_original source given capacity liftedSamples selection active
    Fin.val spec choose (fun slot => (Classical.choose_spec (slotRecord slot)).2)
    (free inputs.order orderAside) (free inputs.generator generatorAside)
    (free inputs.target targetAside) (free reads.count countAside)
    (fun slot => free (samples slot) (sampleAside slot)) before admittedInner).1
  have initialSelection : FirstAccepted.selectedOption selection before.1 = none :=
    selected_initialized cells before.1 initialized
  let options (amount : Nat) := List.ofFn fun slot : Fin capacity =>
    if slot.val < amount then attemptOption source spec (before.1.read (liftedSamples slot))
    else none
  have evaluatedAtCount := evaluated.trans (congrArg₂
    (fun initial outcomes => List.foldl FirstAccepted.retainFirst initial outcomes)
    initialSelection (congrArg options countInner))
  have exactOutput := paidFold_prefix within
    (fun slot => attemptOption source spec (before.1.read (liftedSamples slot))) none
  have returned : FirstAccepted.selectedOption selection (runLoop before).1.1 =
      (List.ofFn fun index : Fin count =>
        attemptOption source spec ((transport.restrict before.1).read
          (samples (Fin.castLE within index)))).foldl FirstAccepted.retainFirst none := by
    refine evaluatedAtCount.trans (exactOutput.trans ?_)
    apply congrArg (fun values => List.foldl FirstAccepted.retainFirst none values)
    apply congrArg List.ofFn
    funext index
    exact congrArg (attemptOption source spec) (original (samples (Fin.castLE within index)))
  let final := (packRecord (runLoop before).1).1.1
  have reading := transport.workspaceTransport_restrict_readsAs final
    (.storage output.toCStorageRef)
  rw [transport.liftWrite_input] at reading
  refine reading.symm.trans ?_
  change ((runLoop before).1.1.applyOp (selectionPack selection liftedOutput)).read
    (.storage liftedOutput.toCStorageRef) = _
  have packed := pack_store selection liftedOutput (runLoop before).1.1
  refine (congrArg (fun store : Store inner =>
    store.read (.storage liftedOutput.toCStorageRef)) packed).trans ?_
  exact (Store.read_write_same (runLoop before).1.1 liftedOutput
    (optionValue (FirstAccepted.selectedOption selection (runLoop before).1.1))).trans
      ((congrArg optionValue returned).trans (by
        unfold recoveryValue optionValue
        cases (List.ofFn fun index : Fin count => attemptOption source spec
          ((transport.restrict before.1).read (samples (Fin.castLE within index)))).foldl
            FirstAccepted.retainFirst none <;> rfl))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
