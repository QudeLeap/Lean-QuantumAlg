/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Prefix
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Distribution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Fold

/-!
# The actual capacity scan selects the original decoded residue

One chronological induction follows the real stage records on the actual
stores. All later inputs retain the original mask, packed draw and interval.
Repacking the joint draw proves exact selection of the original first residue.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def classify (modulus active : Nat) (draw : Fin (2 ^ (residueProposalCount * width)))
    (proposal : Fin residueProposalCount) : Option Nat :=
  let value := (RSA.decodeFixedWidthWords width residueProposalCount draw proposal).val %
    2 ^ active
  if 0 < value ∧ value < modulus then some value else none

/-- Every actual slot implements a single exact update of the existing selector option. -/
lemma slot_selection (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (separated : Proposal.SlotSeparated sample shared scratch)
    (maskFree : scratch.candidate.key ∉ mask.storageKeys) (store : Store ctx)
    (draw : Fin (2 ^ (residueProposalCount * width))) {active modulus : Nat}
    (fits : active ≤ width) (maskValue : (store.read mask).toNat = 2 ^ active - 1)
    (sampled : store.read sample = .bits (PackedSample.storedBits draw))
    (zero : (store.read shared.zero).toNat = 0)
    (modulusValue : (store.read shared.modulus).toNat = modulus) :
    Proposal.selection shared (slotStep (model := model) sample proposal mask shared scratch
      store).1 = (Proposal.selection shared store).or (classify modulus active draw proposal) := by
  let value := (RSA.decodeFixedWidthWords width residueProposalCount draw proposal).val %
    2 ^ active
  have actual := slot_latches (model := model) sample proposal mask shared scratch separated
    maskFree store draw fits maskValue sampled
  dsimp only at actual
  rw [zero, modulusValue] at actual
  unfold Proposal.selection classify
  rw [actual.1, actual.2]
  cases chosen : (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool <;>
    by_cases eligible : 0 < value ∧ value < modulus <;> simp [eligible, value]

/-- The actual chronological fold consumes the same stored draw, mask and modulus throughout. -/
lemma fold_selection (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (separated : Proposal.ScanSeparated sample shared scratch)
    (maskFree : ∀ key ∈ Proposal.slotKeys shared scratch, key ∉ mask.storageKeys)
    (proposals : List (Fin residueProposalCount)) (store : Store ctx)
    (draw : Fin (2 ^ (residueProposalCount * width))) {active modulus : Nat}
    (fits : active ≤ width) (maskValue : (store.read mask).toNat = 2 ^ active - 1)
    (sampled : store.read sample = .bits (PackedSample.storedBits draw))
    (zero : (store.read shared.zero).toNat = 0)
    (modulusValue : (store.read shared.modulus).toNat = modulus) :
    Proposal.selection shared (foldStep (model := model) sample mask shared scratch
      proposals store).1 = proposals.foldl (fun selected proposal =>
        selected.or (classify modulus active draw proposal)) (Proposal.selection shared store) :=
  by
    induction proposals generalizing store with
    | nil => rfl
    | cons proposal rest ih =>
        let next := (slotStep (model := model) sample proposal mask shared scratch store).1
        have preserved {shape : CShape} (input : CInputRef ctx shape)
            (avoids : ∀ key ∈ Proposal.slotKeys shared scratch, key ∉ input.storageKeys) :
            next.read input = store.read input :=
          slot_read_other (model := model) sample proposal mask shared scratch input avoids store
        have nextMask : (next.read mask).toNat = 2 ^ active - 1 :=
          (congrArg CShape.Value.toNat (preserved mask maskFree)).trans maskValue
        have nextSample : next.read sample = .bits (PackedSample.storedBits draw) :=
          (preserved sample separated.sampleFree).trans sampled
        have nextZero : (next.read shared.zero).toNat = 0 :=
          (congrArg CShape.Value.toNat (preserved shared.zero separated.zeroFree)).trans zero
        have nextModulus : (next.read shared.modulus).toNat = modulus :=
          (congrArg CShape.Value.toNat (preserved shared.modulus separated.modulusFree)).trans
            modulusValue
        change Proposal.selection shared (foldStep (model := model) sample mask
          shared scratch rest next).1 = _
        rw [ih next nextMask nextSample nextZero nextModulus, List.foldl_cons]
        rw [slot_selection (model := model) sample proposal mask shared scratch separated.slot
          (maskFree _ (by simp [Proposal.slotKeys, Proposal.prefixKeys])) store draw fits maskValue
          sampled zero modulusValue]

/-- The actual full scan does not alter any read outside its actual slot write support. -/
lemma fold_read_other (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (proposals : List (Fin residueProposalCount)) {shape : CShape} (other : CInputRef ctx shape)
    (separate : ∀ key ∈ Proposal.slotKeys shared scratch, key ∉ other.storageKeys)
    (store : Store ctx) :
    (foldStep (model := model) sample mask shared scratch proposals store).1.read other =
      store.read other := by
  induction proposals generalizing store with
  | nil => rfl
  | cons proposal rest ih =>
      let next := (slotStep (model := model) sample proposal mask shared scratch store).1
      change (foldStep (model := model) sample mask shared scratch rest next).1.read other = _
      exact (ih next).trans
        (slot_read_other sample proposal mask shared scratch other separate store)

private lemma classify_eq_original {extra active : Nat} (modulus : Nat)
    (draw : Fin (2 ^ (residueProposalCount * (extra + active))))
    (proposal : Fin residueProposalCount) :
    classify modulus active draw proposal =
      RSA.classifyResidueProposals modulus (RSA.decodeFixedWidthWords active residueProposalCount
        (split extra active residueProposalCount draw).2) proposal := by
  let value := (RSA.decodeFixedWidthWords (extra + active) residueProposalCount
    draw proposal).val % 2 ^ active
  by_cases eligible : 0 < value ∧ value < modulus <;>
    simp [classify, RSA.classifyResidueProposals, RSA.ResidueEligible, split_decoded,
      eligible, value]

/-- All sixteen actual capacity slots select the same original first residue. -/
lemma scan_first_original {extra active : Nat}
    (sample : CInputRef ctx (SampleShape (extra + active)))
    (mask : CInputRef ctx (.unsignedWord (extra + active)))
    (shared : Proposal.SharedRefs ctx (extra + active))
    (scratch : Proposal.ScratchRefs ctx (extra + active))
    (separated : Proposal.ScanSeparated sample shared scratch)
    (maskFree : ∀ key ∈ Proposal.slotKeys shared scratch, key ∉ mask.storageKeys)
    (store : Store ctx) (draw : Fin (2 ^ (residueProposalCount * (extra + active))))
    {modulus : Nat} (maskValue : (store.read mask).toNat = 2 ^ active - 1)
    (sampled : store.read sample = .bits (PackedSample.storedBits draw))
    (zero : (store.read shared.zero).toNat = 0)
    (modulusValue : (store.read shared.modulus).toNat = modulus)
    (empty : (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool = false) :
    Proposal.selection shared (foldStep (model := model) sample mask shared scratch
      (List.ofFn (fun proposal : Fin residueProposalCount => proposal)) store).1 =
      RSA.firstValidResidue (RSA.classifyResidueProposals modulus
        (RSA.decodeFixedWidthWords active residueProposalCount
          (split extra active residueProposalCount draw).2)) := by
  rw [fold_selection (model := model) sample mask shared scratch separated maskFree _ store draw
    (Nat.le_add_left _ _) maskValue sampled zero modulusValue]
  have initial : Proposal.selection shared store = none := by
    simp only [Proposal.selection, empty, Bool.false_eq_true, ↓reduceIte]
  rw [initial]
  simp only [classify_eq_original]
  change (List.ofFn (id : Fin residueProposalCount → Fin residueProposalCount)).foldl _ none = _
  rw [List.ofFn_id]
  simp only [RSA.firstValidResidue, Fin.findSome?, Fin.foldl_eq_foldl_finRange,
    Option.orElse_eq_orElse, Option.orElse_eq_or]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
