/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import Lean.Elab.Tactic.Omega

/-! # Count the real fixed full selector and every stored leaf -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

private lemma placed_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (body : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum) :
    (placedCircuit (operations := operations) (services := services) physical sameWires body).size =
      2 + body.size := by
  unfold placedCircuit
  rw [Circuit.circuit_unitary_size, unitaryOfEqualWires_size]
  omega

/-- Each fork has fixed native syntax and every compiled leaf contributes its own full size. -/
lemma circuitAt_full_size (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (leafSize : Nat) (uniform : ∀ label, (callback label).size = leafSize)
    (remaining depth : Nat) (fits : depth + remaining = width)
    (offset : Nat) (bounded : offset + 2 ^ remaining ≤ 2 ^ width) :
    (frame.circuitAt physical sameWires callback (SelectorTrie.full remaining)
      depth fits offset bounded).size = 19 * (2 ^ remaining - 1) + 2 ^ remaining * leafSize := by
  induction remaining generalizing depth offset with
  | zero =>
      simp only [SelectorTrie.full, circuitAt, uniform, pow_zero, Nat.sub_self,
        Nat.mul_zero, Nat.one_mul, Nat.zero_add]
  | succ remaining ih =>
      let present : depth < width := by omega
      have leftSize := ih (depth + 1) (by omega) offset (left_bound bounded)
      have rightSize := ih (depth + 1) (by omega) (offset + 2 ^ remaining) (right_bound bounded)
      simp only [SelectorTrie.full, circuitAt, Circuit.circuit_seq_size, placed_size]
      rw [leftSize, rightSize, pow_succ, Nat.mul_right_comm (2 ^ remaining) 2 leafSize]
      have first : (GateSpec.programList physical oracles (frame.leftGates depth present)).size =
          7 := rfl
      have next : ((frame.nextGate depth present).program physical oracles).size = 1 := rfl
      have last : ((frame.clearGate depth present).program physical oracles).size = 1 := rfl
      rw [first, next, last]
      have power := Nat.two_pow_pos remaining
      omega

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
