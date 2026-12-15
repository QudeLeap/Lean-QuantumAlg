/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Table.Path
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Observation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Full
import Lean.Elab.Tactic.Omega

/-! # The actual returned full selector path reconstructs the unchanged input table -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

open Execution

noncomputable section

variable {Data Value : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  (frame : SelectorFrame encoding width) (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (callback : Fin (2 ^ width) →
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
  (record : ∀ label, Store ctx → Store ctx × (callback label).Path)
  (pathWord : ∀ label, (callback label).Path → Value) (idleWord : Value)
  (inputWord : Store ctx → Fin (2 ^ width) → Value)

/-- Each decoded row of the real chronological path reads the same unchanged input table. -/
lemma pathTableAt_record_full
    (kept : ∀ label store, (record label store).1 = store)
    (reads : ∀ label store, pathWord label (record label store).2 = inputWord store label)
    (remaining depth : Nat) (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) (store : Store ctx)
    (label : Fin (2 ^ width)) (lo : offset ≤ label.val) (hi : label.val < offset + 2 ^ remaining) :
    frame.pathTableAt physical sameWires callback pathWord idleWord (SelectorTrie.full remaining)
        depth fits offset bounded
        (frame.circuitAtRecord physical sameWires callback record (SelectorTrie.full remaining)
          depth fits offset bounded store).2 label =
      inputWord store label := by
  induction remaining generalizing depth offset store with
  | zero =>
    let first : Fin (2 ^ width) := ⟨offset, by
      have limit := bounded
      simp only [pow_zero] at limit
      omega⟩
    have same : label = first := by
      apply Fin.ext
      simp only [pow_zero] at hi
      have upper : label.val ≤ offset := by omega
      exact Nat.le_antisymm upper lo
    change pathWord first (record first store).2 = inputWord store label
    exact (reads first store).trans (congrArg (inputWord store) same.symm)
  | succ remaining ih =>
    let afterLeft := (frame.circuitAtRecord physical sameWires callback record
      (SelectorTrie.full remaining) (depth + 1) (by omega) offset (left_bound bounded) store).1
    have leftKept : afterLeft = store := by
      exact frame.circuitAtRecord_observe physical sameWires callback record
        (fun s => s) kept (SelectorTrie.full remaining) (depth + 1) (by omega)
        offset (left_bound bounded) store
    by_cases left : label.val < offset + 2 ^ remaining
    · have selected := ih (depth + 1) (by omega) offset (left_bound bounded) store lo left
      simpa only [SelectorTrie.full, circuitAtRecord, pathTableAt, id_eq, ite_eq_left left]
        using selected
    · have rightLo := Nat.le_of_not_gt left
      have rightHi : label.val < offset + 2 ^ remaining + 2 ^ remaining := by
        rw [pow_succ] at hi
        omega
      have selected := ih (depth + 1) (by omega) (offset + 2 ^ remaining) (right_bound bounded)
        afterLeft rightLo rightHi
      rw [leftKept] at selected
      simpa only [SelectorTrie.full, circuitAtRecord, pathTableAt, id_eq,
        ite_eq_right left, afterLeft, leftKept] using selected

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
