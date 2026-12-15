/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Selection.Correctness

/-! # Actual paid recovery uses the original chronological first-accepted rule -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines
open OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "t" => OrderPreparation.width source

/-- One real attempt either retains its earlier answer or supplies the same original candidate. -/
lemma recoverSample_original
    (inputs : Inputs geom G ctx) (sample : CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (selection : FirstAccepted.Refs ctx t) (separate : (selectorKeys selection).Nodup)
    (spec : ModulusSpec t) (modulus : spec.modulus = source.order)
    (quantum : (geom).oracleModel.Interpretation) :
    ∃ record : Store ctx × (m).HiddenState → (Store ctx × (m).HiddenState) ×
        (recoverSample inputs sample selection).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((m).HiddenState × History)),
        (recoverSample inputs sample selection).execute (recoveryEnvironmentAt (G := G) quantum)
          Reference state = state.mapClassical (fun row =>
            let result := record (row.1, row.2.1)
            (result.1.1, (result.1.2, (row.2.2, result.2))))) ∧
      ∀ before : Store ctx × (m).HiddenState,
        (∀ {shape : CShape} (read : CInputRef ctx shape),
          (∀ key ∈ selectorKeys selection, key ∉ read.storageKeys) →
          (record before).1.1.read read = before.1.read read) ∧
        (inputs.Matches before.1 source →
          FirstAccepted.selectedOption selection (record before).1.1 =
            FirstAccepted.retainFirst (FirstAccepted.selectedOption selection before.1)
              (attemptOption source spec (before.1.read sample))) := by
  let environment := recoveryEnvironmentAt (G := G) quantum
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (read : CInputRef ctx shape),
      (∀ key ∈ selectorKeys selection, key ∉ read.storageKeys) → after.read read = before.read read)
    ∧ (inputs.Matches before source →
      FirstAccepted.selectedOption selection after =
        FirstAccepted.retainFirst (FirstAccepted.selectedOption selection before)
          (attemptOption source spec (before.read sample)))
  unfold recoverSample
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) _ _ _ Post
  intro inner cells distinct transport separated
  let refs := attemptRefs cells
  let inside := liftInputs inputs transport
  let kept := liftSelector selection transport
  let cand := attemptCandidateRef refs
  let eligible := attemptFlagRef refs
  let selectionInputs : FirstAccepted.Inputs inner t := ⟨eligible, cand⟩
  have free (key : StorageKey) (member : key ∈ attemptKeys refs) {shape : CShape}
      (read : CInputRef ctx shape) : key ∉ (transport.liftInput read).storageKeys := by
    exact cells.workspaceCells_transportSeparated_avoids_of_mem transport separated
      ((attemptKeys_cells cells) ▸ member) read
  have refsDistinct : (attemptKeys refs).Nodup := (attemptKeys_cells cells).symm ▸
    cells.workspaceCells_distinct_keys_nodup distinct
  obtain ⟨check, exactCheck, checkCorrect⟩ :=
    recoverSampleChecks_original source spec modulus inside (transport.liftInput sample) refs
      refsDistinct (fun key member => ⟨free key member inputs.generator, free key member
        inputs.target⟩) quantum
  let checkCode := recoverSampleChecks inside (transport.liftInput sample) refs
  let keepCode := FirstAccepted.circuit (model := m) selectionInputs kept
  let record (before : Store inner × (m).HiddenState) :=
    let after := FirstAccepted.step (model := m) selectionInputs kept before.1
    ((after.1, before.2), after.2)
  refine ⟨Circuit.sequenceRecord checkCode keepCode check record,
    Circuit.execute_sequenceRecord (environment := environment) checkCode keepCode check record
      exactCheck (fun Ref {_} _ state => (FirstAccepted.firstAccepted_execute
        (environment := environment) (model := m) selectionInputs kept Ref state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)), ?_⟩
  intro before _initialized
  let checked := (check before).1.1
  let final := (record (check before).1).1.1
  have original : transport.ReadsAs (transport.restrict before.1) before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have finalReads : transport.ReadsAs (transport.restrict final) final :=
    transport.workspaceTransport_restrict_readsAs final
  have checkedReads {shape : CShape} (read : CInputRef ctx shape) :
      checked.read (transport.liftInput read) = before.1.read (transport.liftInput read) :=
    (checkCorrect before).1 _ (fun key member => free key member read)
  have separateRead : FirstAccepted.Separated selectionInputs kept := by
    constructor
    · intro present
      apply free refs.acceptedCandidate.key (by simp [attemptKeys])
        (FirstAccepted.cellRead selection.available)
      simp only [kept, liftSelector, selectionInputs, eligible, attemptFlagRef,
        transport.liftWrite_key, CInputRef.storageKeys, List.mem_singleton] at present
      simp only [FirstAccepted.cellRead, transport.liftInput_storageKeys,
        CInputRef.storageKeys, List.mem_singleton]
      exact present.symm
    · intro present
      apply free refs.candidate.key (by simp [attemptKeys])
        (FirstAccepted.cellRead selection.available)
      simp only [kept, liftSelector, selectionInputs, cand, attemptCandidateRef,
        transport.liftWrite_key, CInputRef.storageKeys, List.mem_singleton] at present
      simp only [FirstAccepted.cellRead, transport.liftInput_storageKeys,
        CInputRef.storageKeys, List.mem_singleton]
      exact present.symm
    · intro present
      apply free refs.candidate.key (by simp [attemptKeys])
        (FirstAccepted.cellRead selection.take)
      simp only [kept, liftSelector, selectionInputs, cand, attemptCandidateRef,
        transport.liftWrite_key, CInputRef.storageKeys, List.mem_singleton] at present
      simp only [FirstAccepted.cellRead, transport.liftInput_storageKeys,
        CInputRef.storageKeys, List.mem_singleton]
      exact present.symm
    all_goals
      simp only [kept, liftSelector, transport.liftWrite_key]
      intro equality
      simp [selectorKeys, equality] at separate
  constructor
  · intro shape read disjoint
    have preserved := FirstAccepted.firstAccepted_read_other (model := m) selectionInputs kept
      (transport.liftInput read)
      (by simpa [kept, liftSelector, transport.liftWrite_key, transport.liftInput_storageKeys]
        using disjoint selection.available.key (by simp [selectorKeys]))
      (by simpa [kept, liftSelector, transport.liftWrite_key, transport.liftInput_storageKeys]
        using disjoint selection.take.key (by simp [selectorKeys]))
      (by simpa [kept, liftSelector, transport.liftWrite_key, transport.liftInput_storageKeys]
        using disjoint selection.accepted.key (by simp [selectorKeys]))
      (by simpa [kept, liftSelector, transport.liftWrite_key, transport.liftInput_storageKeys]
        using disjoint selection.selected.key (by simp [selectorKeys])) checked
    exact (finalReads read).symm.trans (preserved.trans
      ((checkedReads read).trans (original read)))
  · intro given
    have bound : inside.Matches before.1 source :=
      ⟨given.geometry_eq, (congrArg CShape.Value.toNat (original inputs.order)).trans
        given.order_eq, (original inputs.generator).trans given.generator_eq,
        (original inputs.target).trans given.target_eq⟩
    have correct := (checkCorrect before).2 bound
    have keptOriginal : FirstAccepted.selectedOption kept checked =
        FirstAccepted.selectedOption selection (transport.restrict before.1) := by
      rw [selected_restrict]
      unfold FirstAccepted.selectedOption
      simp only [kept, liftSelector, FirstAccepted.cellRead, ← transport.liftWrite_input,
        checkedReads]
    have answer := FirstAccepted.firstAccepted_selectedOption (model := m) selectionInputs kept
      separateRead checked
    have sampleRead := original sample
    rw [selected_restrict]
    change FirstAccepted.selectedOption kept final = _
    refine answer.trans ?_
    unfold selectionInputs
    rw [keptOriginal]
    change FirstAccepted.retainFirst _ (if (checked.read eligible).toBool then
      some (checked.read cand) else none) = _
    have candidate : checked.read cand =
        attemptCandidateValue spec (before.1.read (transport.liftInput sample)) := correct.1
    have accepted : checked.read eligible =
        .bit (attemptAcceptedValue source spec (before.1.read (transport.liftInput sample))) :=
      correct.2
    rw [candidate, accepted, sampleRead]
    rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
