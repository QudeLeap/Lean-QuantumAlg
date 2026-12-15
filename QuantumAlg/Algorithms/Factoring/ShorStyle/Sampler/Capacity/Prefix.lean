/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Selection

/-!
# Exact masked proposal on the real chronological sampler prefix

The actual decoder, native mask and original interval comparisons retain the
complete state and all three chronological path segments. The resulting
candidate equals the low active word of the same physically stored proposal.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} {environment : model.Environment}

/-- Complete decoder, masked word and interval-comparison record. -/
def prefixStep (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (original : Store ctx) : Store ctx × (maskedPrefix (model := model) sample proposal
      mask shared scratch).Path :=
  let decoded := Proposal.decodedStep (model := model) sample proposal scratch original
  let masked := BitWord.instructionStep (execution := model)
    (Mask.lowOp mask scratch.candidate) decoded.1
  let compared := Proposal.comparisonStep (model := model) shared scratch masked.1
  (compared.1, (decoded.2, (masked.2, compared.2)))

/-- Every actual quantum-reference block follows the same complete classical record. -/
lemma prefix_execute (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (maskedPrefix (model := model) sample proposal mask shared scratch).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let actual := prefixStep sample proposal mask shared scratch entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord
    (TerminalDecode.intoFromBitRefs (model := model) .littleEndian
      (PackedSample.proposalRefs sample proposal) scratch.candidate)
    (.seq (BitWord.instruction (execution := model) (Mask.lowOp mask scratch.candidate))
      (Proposal.comparisonBody (model := model) shared scratch)) environment
    (Proposal.decodedStep (model := model) sample proposal scratch)
    (fun store =>
      let maskStep := BitWord.instructionStep (execution := model)
        (Mask.lowOp mask scratch.candidate) store
      let compareStep := Proposal.comparisonStep (model := model) shared scratch maskStep.1
      (compareStep.1, (maskStep.2, compareStep.2))) ?_ ?_ Reference state
  · intro reference history _ input
    exact (TerminalDecode.terminalDecode_fold_execute scratch.candidate _ reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ input
    exact Circuit.execute_sequenceStoreRecord
      (BitWord.instruction (execution := model) (Mask.lowOp mask scratch.candidate))
      (Proposal.comparisonBody shared scratch) environment
      (BitWord.instructionStep (execution := model) (Mask.lowOp mask scratch.candidate))
      (Proposal.comparisonStep shared scratch)
      (fun _ _ _ current => BitWord.bitWord_instruction_execute (Mask.lowOp mask scratch.candidate)
        environment current)
      (fun localReference _ _ current => Proposal.proposalComparison_execute shared scratch
        localReference current) reference input

/-- The actual paid prefix decides the range of the correctly masked original proposal. -/
lemma prefix_candidate_eligible (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (separated : Proposal.SlotSeparated sample shared scratch)
    (maskFree : scratch.candidate.key ∉ mask.storageKeys) (store : Store ctx)
    (draw : Fin (2 ^ (residueProposalCount * width))) {active : Nat} (fits : active ≤ width)
    (maskValue : (store.read mask).toNat = 2 ^ active - 1)
    (sampled : store.read sample = .bits (PackedSample.storedBits draw)) :
    let value := (RSA.decodeFixedWidthWords width residueProposalCount draw proposal).val %
      2 ^ active
    let result := (prefixStep (model := model) sample proposal mask shared scratch store).1
    (result.read (FirstAccepted.cellRead scratch.candidate)).toNat = value ∧
      (result.read (FirstAccepted.cellRead scratch.eligible)).toBool =
        decide ((store.read shared.zero).toNat < value ∧
          value < (store.read shared.modulus).toNat) := by
    let decoded := (Proposal.decodedStep (model := model) sample proposal scratch store).1
    let masked := decoded.applyOp (Mask.lowOp mask scratch.candidate)
    have decodedValue := Proposal.proposalDecoded_read_source
      (model := model) sample proposal scratch store draw separated.candidateSample sampled
    have decoded_read {shape : CShape} (input : CInputRef ctx shape)
        (avoids : scratch.candidate.key ∉ input.storageKeys) :
        decoded.read input = store.read input :=
      TerminalDecode.terminalDecode_fold_read_other (model := model)
        scratch.candidate _ store input avoids
    have candidateValue := Mask.lowOp_read mask scratch.candidate decoded fits
      (by rw [decoded_read mask maskFree, maskValue])
    change (decoded.read (FirstAccepted.cellRead scratch.candidate)).toNat = _ at decodedValue
    change (masked.read (FirstAccepted.cellRead scratch.candidate)).toNat =
      (decoded.read (FirstAccepted.cellRead scratch.candidate)).toNat % 2 ^ active at candidateValue
    have masked_read {shape : CShape} (input : CInputRef ctx shape)
        (avoids : scratch.candidate.key ∉ input.storageKeys) :
        masked.read input = store.read input :=
      (Store.read_applyOp_of_not_mem_storageKeys decoded (Mask.lowOp mask scratch.candidate)
        input avoids).trans (decoded_read input avoids)
    rw [decodedValue] at candidateValue
    have eligible := Proposal.proposalComparison_eligible shared scratch separated.comparison
      masked
    rw [masked_read shared.zero separated.candidateZero,
      masked_read shared.modulus separated.candidateModulus, candidateValue] at eligible
    exact ⟨(congrArg CShape.Value.toNat (Proposal.proposalComparison_candidate shared scratch
      separated.comparison masked)).trans candidateValue, eligible⟩

/-- The paid mask overwrites only the same actual candidate already written by the decoder. -/
lemma prefix_read_other (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    {shape : CShape} (other : CInputRef ctx shape)
    (separate : ∀ key ∈ Proposal.prefixKeys scratch, key ∉ other.storageKeys)
    (store : Store ctx) :
    (prefixStep (model := model) sample proposal mask shared scratch store).1.read other =
      store.read other := by
  let decoded := (Proposal.decodedStep (model := model) sample proposal scratch store).1
  let masked := decoded.applyOp (Mask.lowOp mask scratch.candidate)
  have readDecoded : decoded.read other = store.read other :=
    TerminalDecode.terminalDecode_fold_read_other (model := model) scratch.candidate _ store
      other (separate _ (by simp [Proposal.prefixKeys]))
  change (Proposal.comparisonStore shared scratch masked).read other = store.read other
  unfold Proposal.comparisonStore
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (Proposal.eligibleOp scratch) other
      (separate scratch.eligible.key (by simp [Proposal.prefixKeys])),
    Store.read_applyOp_of_not_mem_storageKeys _ (Proposal.belowOp shared scratch) other
      (separate scratch.belowModulus.key (by simp [Proposal.prefixKeys])),
    Store.read_applyOp_of_not_mem_storageKeys _ (Proposal.positiveOp shared scratch) other
      (separate scratch.positive.key (by simp [Proposal.prefixKeys])),
    Store.read_applyOp_of_not_mem_storageKeys _ (Proposal.extendOp scratch) other
      (separate scratch.extended.key (by simp [Proposal.prefixKeys]))]
  exact (Store.read_applyOp_of_not_mem_storageKeys decoded (Mask.lowOp mask scratch.candidate)
    other (separate scratch.candidate.key (by simp [Proposal.prefixKeys]))).trans readDecoded

/-- The actual masked prefix and selector return the complete real slot record. -/
def slotStep (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (store : Store ctx) : Store ctx × (slot (model := model) sample proposal
      mask shared scratch).Path :=
  let prefixed := prefixStep (model := model) sample proposal mask shared scratch store
  let selected := FirstAccepted.step (model := model) (Proposal.selectorInputs scratch)
    shared.selector prefixed.1
  (selected.1, (prefixed.2, selected.2))

/-- Actual selector updates are made after the actual masked proposal record. -/
lemma slot_execute (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (slot (model := model) sample proposal mask shared scratch).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let actual := slotStep sample proposal mask shared scratch entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment)
    (maskedPrefix (model := model) sample proposal mask shared scratch)
    (FirstAccepted.circuit (Proposal.selectorInputs scratch) shared.selector)
    (Circuit.preserveHiddenRecord (model := model) (prefixStep sample proposal
      mask shared scratch))
    (Circuit.preserveHiddenRecord (model := model) (FirstAccepted.step (Proposal.selectorInputs
      scratch) shared.selector)) ?_ (FirstAccepted.firstAccepted_execute
      (Proposal.selectorInputs scratch) shared.selector) Reference state).trans ?_
  · intro reference history _ input
    exact (prefix_execute sample proposal mask shared scratch reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual slot preserves every read outside the original nine written cells. -/
lemma slot_read_other (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    {shape : CShape} (other : CInputRef ctx shape)
    (separate : ∀ key ∈ Proposal.slotKeys shared scratch, key ∉ other.storageKeys)
    (store : Store ctx) :
    (slotStep (model := model) sample proposal mask shared scratch store).1.read other =
      store.read other := by
  change (FirstAccepted.step (model := model) (Proposal.selectorInputs scratch) shared.selector
    (prefixStep (model := model) sample proposal mask shared scratch store).1).1.read other = _
  refine (FirstAccepted.firstAccepted_read_other (model := model)
    (Proposal.selectorInputs scratch) shared.selector other
    (separate _ (by simp [Proposal.slotKeys])) (separate _ (by simp [Proposal.slotKeys]))
    (separate _ (by simp [Proposal.slotKeys]))
    (separate _ (by simp [Proposal.slotKeys])) _).trans ?_
  exact prefix_read_other sample proposal mask shared scratch other
    (fun key member => separate key (List.mem_append_left _ member)) store

/-- The paid masked slot keeps an earlier choice or stores the same low active word. -/
lemma slot_latches (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (separated : Proposal.SlotSeparated sample shared scratch)
    (maskFree : scratch.candidate.key ∉ mask.storageKeys) (store : Store ctx)
    (draw : Fin (2 ^ (residueProposalCount * width))) {active : Nat} (fits : active ≤ width)
    (maskValue : (store.read mask).toNat = 2 ^ active - 1)
    (sampled : store.read sample = .bits (PackedSample.storedBits draw)) :
    let candidate := (RSA.decodeFixedWidthWords width residueProposalCount draw proposal).val %
      2 ^ active
    let eligible := decide ((store.read shared.zero).toNat < candidate ∧
      candidate < (store.read shared.modulus).toNat)
    let accepted := (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool
    let selected := FirstAccepted.cellRead shared.selector.selected
    let final := (slotStep (model := model) sample proposal mask shared scratch store).1
    (final.read (FirstAccepted.cellRead shared.selector.accepted)).toBool =
        (accepted || eligible) ∧
      (final.read selected).toNat =
        if (!accepted) && eligible then candidate else (store.read selected).toNat := by
  let prefixed := (prefixStep (model := model) sample proposal mask shared scratch store).1
  let accepted := FirstAccepted.cellRead shared.selector.accepted
  let selected := FirstAccepted.cellRead shared.selector.selected
  have choice := prefix_candidate_eligible (model := model) sample proposal mask shared scratch
    separated maskFree store draw fits maskValue sampled
  have sameAccepted : prefixed.read accepted = store.read accepted :=
    prefix_read_other sample proposal mask shared scratch accepted
      (fun key member equal => separated.prefixAccepted key member (List.mem_singleton.mp equal))
      store
  have sameSelected : prefixed.read selected = store.read selected :=
    prefix_read_other sample proposal mask shared scratch selected
      (fun key member equal => separated.prefixSelected key member (List.mem_singleton.mp equal))
      store
  have latches := FirstAccepted.firstAccepted_latches (model := model)
    (Proposal.selectorInputs scratch) shared.selector separated.selector prefixed
  dsimp only at choice latches ⊢
  change _ = ((prefixed.read accepted).toBool ||
    (prefixed.read (FirstAccepted.cellRead scratch.eligible)).toBool) ∧
    _ = if (!(prefixed.read accepted).toBool) &&
      (prefixed.read (FirstAccepted.cellRead scratch.eligible)).toBool then
        prefixed.read (FirstAccepted.cellRead scratch.candidate) else prefixed.read selected
      at latches
  rw [sameAccepted, sameSelected, choice.2] at latches
  refine ⟨latches.1, ?_⟩
  have observed := congrArg CShape.Value.toNat latches.2
  have valueEq : (prefixed.read (FirstAccepted.cellRead scratch.candidate)).toNat = _ := choice.1
  apply observed.trans
  split <;> simp_all only [selected]

/-- Chronological full path of every actual paid and masked proposal slot. -/
def foldStep (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    (proposals : List (Fin residueProposalCount)) → Store ctx →
      Store ctx × (fold (model := model) sample mask shared scratch proposals).Path
  | [], store => (store, ())
  | proposal :: rest, store =>
      let selected := slotStep (model := model) sample proposal mask shared scratch store
      let later := foldStep sample mask shared scratch rest selected.1
      (later.1, (selected.2, later.2))

/-- The actual scan retains the complete original Reference and exact configured chronology. -/
lemma fold_execute (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (proposals : List (Fin residueProposalCount)) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (fold (model := model) sample mask shared scratch proposals).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let actual := foldStep sample mask shared scratch proposals entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  induction proposals generalizing Reference History with
  | nil =>
      exact (Circuit.execute_id_mapClassical (environment := environment) Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons proposal rest ih =>
      exact Circuit.execute_sequenceStoreRecord
        (slot (model := model) sample proposal mask shared scratch)
        (fold (model := model) sample mask shared scratch rest) environment
        (slotStep sample proposal mask shared scratch) (foldStep sample mask shared scratch rest)
        (fun reference _ _ input => slot_execute sample proposal mask shared scratch
          reference input)
        (fun reference _ _ input => ih reference input) Reference state

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
