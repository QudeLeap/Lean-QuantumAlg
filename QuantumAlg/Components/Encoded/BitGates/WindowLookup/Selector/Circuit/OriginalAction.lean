/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics
import Lean.Elab.Tactic.Omega

/-! # The chronological Store and operator of the physical selector -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}

private def originalSelectorAction (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (rowStore : Fin (2 ^ width) → Store ctx → Store ctx)
    (rowOperator : Fin (2 ^ width) → Store ctx → UnitaryOperator ctx.register)
    (environment : oracles.Interpretation) :
    {remaining : Nat} → (tree : SelectorTrie remaining) → (depth : Nat) →
      (fits : depth + remaining = width) → (offset : Nat) →
        (bounded : offset + 2 ^ remaining ≤ 2 ^ width) → Store ctx →
          Store ctx × UnitaryOperator ctx.register
  | _, .skip _, _, _, _, _, store => (store, 1)
  | 0, .leaf, _, _, offset, bounded, store =>
      let label : Fin (2 ^ width) := ⟨offset, by
        have enough := bounded
        simp only [pow_zero] at enough
        omega⟩
      (rowStore label store, rowOperator label store)
  | remaining + 1, .fork left right, depth, fits, offset, bounded, store =>
      let present : depth < width := by omega
      let lower := frame.originalSelectorAction physical sameWires rowStore rowOperator
        environment left (depth + 1) (by omega) offset (left_bound bounded) store
      let upper := frame.originalSelectorAction physical sameWires rowStore rowOperator
        environment right (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded) lower.1
      let enter := (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (GateSpec.programList physical oracles (frame.leftGates depth present))).matrix environment
      let selectNext := (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        ((frame.nextGate depth present).program physical oracles)).matrix environment
      let clear := (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        ((frame.clearGate depth present).program physical oracles)).matrix environment
      (upper.1, clear * upper.2 * selectNext * lower.2 * enter)

/-- The executed selector record and operator have the same Store-only recurrence. -/
private lemma circuitAt_matches_original {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    (frame : SelectorFrame encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (record : ∀ label, Store ctx → Store ctx × (callback label).Path)
    (operator : Fin (2 ^ width) → Store ctx → UnitaryOperator ctx.register)
    (rowStore : Fin (2 ^ width) → Store ctx → Store ctx)
    (rowOperator : Fin (2 ^ width) → Store ctx → UnitaryOperator ctx.register)
    (rows : ∀ label store, (record label store).1 = rowStore label store ∧
      operator label store = rowOperator label store)
    (environment : oracles.Interpretation) {remaining : Nat} (tree : SelectorTrie remaining)
    (depth : Nat) (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) (store : Store ctx) :
    let original := frame.originalSelectorAction physical sameWires rowStore rowOperator
      environment tree depth fits offset bounded store
    (frame.circuitAtRecord physical sameWires callback record tree depth fits offset
      bounded store).1 = original.1 ∧
    frame.circuitAtOperator physical sameWires callback record operator environment
      tree depth fits offset bounded store = original.2 := by
  induction tree generalizing depth offset store with
  | skip amount => exact ⟨rfl, rfl⟩
  | leaf => exact rows _ _
  | @fork remaining left right leftIH rightIH =>
      let lower := frame.originalSelectorAction physical sameWires rowStore rowOperator
        environment left (depth + 1) (by omega) offset (left_bound bounded) store
      have sameLower := leftIH (depth + 1) (by omega) offset (left_bound bounded) store
      have sameUpper := rightIH (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded) lower.1
      dsimp only [circuitAtRecord, circuitAtOperator, originalSelectorAction]
      rw [sameLower.1]
      exact ⟨sameUpper.1, by rw [sameUpper.2, sameLower.2]⟩

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
