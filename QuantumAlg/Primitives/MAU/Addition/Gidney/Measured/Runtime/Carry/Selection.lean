/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Program

/-!
# Exact selected native words of runtime carry recursion

The complete stored word supplies every low-prefix bit without a copied or
truncated classical cell. Both original carry forms retain their literal gate
lists, including all affine-control conjugations and the clean-low omission.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

/-- The complete forward native word selected by the actual stored arithmetic bits. -/
def selectedWord (cleanLow : Bool) (constant : BitVec width) :
    {length : Nat} → CarryLayout encoding length → List (GateSpec encoding)
  | 0, _ => []
  | length + 1, layout =>
      if positive : 0 < length then
        (if cleanLow && decide (length ≤ 1) then [] else
          descending layout (constant.getLsbD length) positive) ++
          selectedWord cleanLow constant layout.lower ++
            top layout (constant.getLsbD length) ++
              ascending layout (constant.getLsbD length) positive
      else top layout (constant.getLsbD length) ++ low layout (constant.getLsbD 0)

private lemma prefix_bit (constant : BitVec width) {length index : Nat}
    (bounded : index < length) :
    (constant.setWidth length).getLsbD index = constant.getLsbD index := by
  simp only [BitVec.getLsbD_setWidth, decide_eq_true bounded, Bool.true_and]

/-- Ordinary recursion selects exactly the original native word, at any prefix width. -/
lemma selectedWord_ordinary (constant : BitVec width) :
    ∀ {length : Nat} (layout : CarryLayout encoding length),
      selectedWord false constant layout = layout.gates (constant.setWidth length) := by
  intro length
  induction length with
  | zero => intro layout; rfl
  | succ length induction =>
      intro layout
      by_cases positive : 0 < length
      · rw [selectedWord, CarryLayout.gates, dite_eq_left positive, dite_eq_left positive]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, induction,
          descending_original, ascending_original, top_original,
          prefix_bit constant (by omega : length < length + 1),
          BitVec.setWidth_setWidth_of_le constant (by omega : length ≤ length + 1)]
      · rw [selectedWord, CarryLayout.gates, dite_eq_right positive, dite_eq_right positive]
        rw [top_original, low_original, prefix_bit constant (by omega : length < length + 1),
          prefix_bit constant (by omega : 0 < length + 1)]

/-- The optimized recursion omits exactly the same original descending row. -/
lemma selectedWord_clean (constant : BitVec width) :
    ∀ {length : Nat} (layout : CarryLayout encoding length),
      selectedWord true constant layout = layout.cleanLowGates (constant.setWidth length) := by
  intro length
  induction length with
  | zero => intro layout; rfl
  | succ length induction =>
      intro layout
      by_cases positive : 0 < length
      · rw [selectedWord, CarryLayout.cleanLowGates,
          dite_eq_left positive, dite_eq_left positive]
        simp only [Bool.true_and, induction, descending_original, ascending_original,
          top_original, prefix_bit constant (by omega : length < length + 1),
          BitVec.setWidth_setWidth_of_le constant (by omega : length ≤ length + 1)]
        by_cases omitted : length ≤ 1
        · rw [decide_eq_true omitted, ite_eq_left rfl, ite_eq_right (by omega : ¬ 1 < length)]
        · rw [decide_eq_false omitted, ite_eq_right (by decide : ¬ false = true),
            ite_eq_left (by omega : 1 < length)]
      · rw [selectedWord, CarryLayout.cleanLowGates,
          dite_eq_right positive, dite_eq_right positive]
        rw [top_original, low_original, prefix_bit constant (by omega : length < length + 1),
          prefix_bit constant (by omega : 0 < length + 1)]

/-- A single structural stored bit selects the corresponding complete native carry arm. -/
lemma selected_row (backward : Bool) (bit : Bool)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    (if bit then orderedWord backward whenTrue else orderedWord backward whenFalse) =
      orderedWord backward (if bit then whenTrue else whenFalse) := by
  cases bit <;> rfl

/-- Reversal preserves the original order within each native inverse factor. -/
lemma orderedWord_append (backward : Bool) (first second : List (GateSpec encoding)) :
    orderedWord backward (first ++ second) =
      if backward then orderedWord backward second ++ orderedWord backward first
        else orderedWord backward first ++ orderedWord backward second := by
  cases backward
  · rfl
  · exact List.reverse_append

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry
