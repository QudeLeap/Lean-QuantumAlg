/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Gates

/-!
# Recursive carry circuits reading an existing runtime word

Both native possibilities are stored at each arithmetic bit. Reversing the
native carry word reverses only its unitary factors; it never reverses a
measurement. The clean-low form omits precisely the original descending row.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Reverse the chronological native gate word when uncomputing a carry prefix. -/
def orderedWord (backward : Bool) (gates : List (GateSpec encoding)) :
    List (GateSpec encoding) :=
  if backward then gates.reverse else gates

/-- Native reversal changes the order of complete factors, including empty factors. -/
def orderedCode (backward : Bool)
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) : Circuit (.quantum AlgorithmGate.model oracles operations services)
        ctx ctx false :=
  if backward then second.seq first else first.seq second

/-- The source word contains the same low arithmetic positions as every truncated prefix. -/
def position {length : Nat} (within : length + 1 ≤ width) : Fin width :=
  ⟨length, by omega⟩

/-- Both forward or reversed native possibilities are fixed before reading the source bit. -/
def row (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  bitChoice physical sameWires source index
    (orderedWord backward whenTrue) (orderedWord backward whenFalse)

/-- The actual carry program stores a linear number of fixed bit comparisons. -/
def code (cleanLow backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    {length : Nat} → CarryLayout encoding length → length ≤ width →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false
  | 0, _, _ => Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx
  | length + 1, layout, within =>
      let atTop := position within
      let topCode := row backward physical sameWires source atTop
        (top layout true) (top layout false)
      if positive : 0 < length then
        let first := if cleanLow && decide (length ≤ 1) then
          Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx else
          row backward physical sameWires source atTop
            (descending layout true positive) (descending layout false positive)
        let lower := code cleanLow backward physical sameWires source layout.lower (by omega)
        let last := row backward physical sameWires source atTop
          (ascending layout true positive) (ascending layout false positive)
        orderedCode backward first
          (orderedCode backward lower (orderedCode backward topCode last))
      else
        orderedCode backward topCode
          (row backward physical sameWires source ⟨0, by omega⟩
            (low layout true) (low layout false))

/-- Reversing a native factor does not change its stored number of gates. -/
lemma orderedWord_length (backward : Bool) (gates : List (GateSpec encoding)) :
    (orderedWord backward gates).length = gates.length := by
  cases backward
  · rfl
  · exact List.length_reverse

/-- The chosen chronological order retains both complete stored circuits. -/
lemma orderedCode_size (backward : Bool)
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) :
    (orderedCode backward first second).size = 1 + first.size + second.size := by
  cases backward
  · rfl
  · change 1 + second.size + first.size = 1 + first.size + second.size
    omega

/-- Every bit comparison counts both full native arms and the two physical placements. -/
lemma row_size (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    (row (oracles := oracles) (operations := operations) (services := services)
      backward physical sameWires source index whenTrue whenFalse).size =
        2 * (whenTrue.length + whenFalse.length) + 7 := by
  rw [row, bitChoice_size, orderedWord_length, orderedWord_length]

/-- A literal bound covers forward, reversed, ordinary and clean-low syntax at every width. -/
lemma code_size (cleanLow backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    ∀ {length : Nat} (layout : CarryLayout encoding length) (within : length ≤ width),
      (code (oracles := oracles) (operations := operations) (services := services)
        cleanLow backward physical sameWires source layout within).size ≤ 46 * length + 1 := by
  intro length
  induction length with
  | zero =>
      intro layout within
      change 1 ≤ 1
      exact Nat.le_refl 1
  | succ length induction =>
      intro layout within
      have topSize : (row (oracles := oracles) (operations := operations)
          (services := services) backward physical sameWires source (position within)
          (top layout true) (top layout false)).size = 9 := by
        rw [row_size]
        rfl
      by_cases positive : 0 < length
      · have lowerSize := induction layout.lower (by omega : length ≤ width)
        have descendingSize : (row (oracles := oracles) (operations := operations)
            (services := services) backward physical sameWires source (position within)
            (descending layout true positive) (descending layout false positive)).size = 15 := by
          rw [row_size]
          rfl
        have ascendingSize : (row (oracles := oracles) (operations := operations)
            (services := services) backward physical sameWires source (position within)
            (ascending layout true positive) (ascending layout false positive)).size = 19 := by
          rw [row_size]
          rfl
        rw [code, dite_eq_left positive]
        dsimp only
        simp only [orderedCode_size, topSize, ascendingSize]
        split <;> simp only [descendingSize, Circuit.size] <;> omega
      · have lowSize : (row (oracles := oracles) (operations := operations)
            (services := services) backward physical sameWires source ⟨0, by omega⟩
            (low layout true) (low layout false)).size = 13 := by
          rw [row_size]
          simp only [low, dite_eq_left (by omega : 0 < length + 1)]
          rfl
        rw [code, dite_eq_right positive]
        rw [orderedCode_size, topSize, lowSize]
        omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry
