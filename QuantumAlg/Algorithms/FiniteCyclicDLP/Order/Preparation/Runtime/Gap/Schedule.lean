/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot
import Init.Data.List.FinRange

/-! # The complete finite gap phase in the old increasing order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

/-- The two public bit positions that determine an available slot. -/
abbrev SlotPair (width : Nat) :=
  (lower : Fin (width + 1)) × {upper : Fin (width + 1) // lower < upper}

private def slotOfUpper {width : Nat} (lower upper : Fin (width + 1)) :
    Option (SlotPair width) :=
  if ordered : lower < upper then some ⟨lower, ⟨upper, ordered⟩⟩ else none

private def slotRow {width : Nat} (lower : Fin (width + 1)) : List (SlotPair width) :=
  (List.finRange (width + 1)).filterMap (slotOfUpper lower)

/-- Store all physical pairs in increasing lower and then upper position. -/
def slotPairs (width : Nat) : List (SlotPair width) :=
  (List.finRange (width + 1)).flatMap slotRow

private lemma slotOfUpper_positions {width : Nat} {lower upper : Fin (width + 1)}
    {pair : SlotPair width} (encoded : slotOfUpper lower upper = some pair) :
    pair.1 = lower ∧ pair.2.val = upper := by
  unfold slotOfUpper at encoded
  split at encoded
  · cases encoded
    exact ⟨rfl, rfl⟩
  · contradiction

/-- Every possible physical adjacent-bit candidate has a statically enumerated slot. -/
lemma mem_slotPairs {width : Nat} (pair : SlotPair width) : pair ∈ slotPairs width := by
  apply List.mem_flatMap.mpr
  refine ⟨pair.1, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
  refine ⟨pair.2.val, List.mem_finRange _, ?_⟩
  rcases pair with ⟨lower, upper, ordered⟩
  simp only [slotOfUpper, dite_eq_left ordered]

/-- Even before the paid filtering, the available slots have strict lexicographic order. -/
lemma slotPairs_ordered (width : Nat) : (slotPairs width).Pairwise
    (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.val < b.2.val) := by
  have indices : (List.finRange (width + 1)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro left right leftLt rightLt before
    simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using before
  unfold slotPairs
  apply List.pairwise_flatMap.mpr
  constructor
  · intro lower _
    unfold slotRow
    refine indices.filterMap (slotOfUpper lower) ?_
    intro first second before left leftEq right rightEq
    obtain ⟨leftLower, leftUpper⟩ := slotOfUpper_positions leftEq
    obtain ⟨rightLower, rightUpper⟩ := slotOfUpper_positions rightEq
    exact Or.inr ⟨leftLower.trans rightLower.symm, by rwa [leftUpper, rightUpper]⟩
  · apply indices.imp
    intro first second before left leftMem right rightMem
    obtain ⟨_, _, leftEq⟩ := List.mem_filterMap.mp leftMem
    obtain ⟨_, _, rightEq⟩ := List.mem_filterMap.mp rightMem
    exact Or.inl (by rwa [(slotOfUpper_positions leftEq).1, (slotOfUpper_positions rightEq).1])

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (physical : ∀ pair : SlotPair width, OpenRotationPlacement
      (position pair.1) (position pair.2.val) oneBit (readWord (suffix pair.1)))

private def slotFold {allowAllocation : Bool}
    (atPair : SlotPair width →
      Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
        ctx ctx allowAllocation) : List (SlotPair width) →
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
      ctx ctx allowAllocation
  | [] => Circuit.id (model := .quantum (AlgorithmGate.Ratio.model 1 (width + 1))
      oracles BitWord.model) ctx
  | pair :: remaining =>
      (atPair pair).seq (slotFold atPair remaining)

/-- Execute the fixed list of gap slots using the retained suffix scan. -/
def paidGapSlots (allowAllocation : Bool := true) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
      ctx ctx allowAllocation :=
  slotFold
    (fun pair => paidSlot scratch order zero one suffix oneBit position qubit
      pair.1 pair.2.val pair.2.property (physical pair) allowAllocation) (slotPairs width)

/-- Copy and shift the actual order once before executing the fixed list of gap slots. -/
def paidGapSchedule (allowAllocation : Bool := true) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
      ctx ctx allowAllocation :=
  (suffixScan order suffix (model := .quantum (AlgorithmGate.Ratio.model 1 (width + 1))
    oracles BitWord.model) allowAllocation).seq
      (paidGapSlots scratch order zero one suffix oneBit position qubit physical allowAllocation)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
