/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector
import Lean.Elab.Tactic.Omega

/-! # Every hybrid selector path reconstructs one literal word per row -/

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
  (pathWord : ∀ label, (callback label).Path → Value) (idleWord : Value)

/-- The actual path contains the left and right callback paths in the original row order. -/
def pathTableAt :
    {remaining : Nat} → (tree : SelectorTrie remaining) → (depth : Nat) →
      (fits : depth + remaining = width) → (offset : Nat) →
      (bounded : offset + 2 ^ remaining ≤ 2 ^ width) →
      (frame.circuitAt physical sameWires callback tree depth fits offset bounded).Path →
      Fin (2 ^ width) → Value
  | _, .skip _, _, _, _, _, _ => fun _ => idleWord
  | 0, .leaf, _, _, offset, bounded, path => fun _ =>
      pathWord ⟨offset, by have limit := bounded; simp only [pow_zero] at limit; omega⟩ path
  | remaining + 1, .fork left right, depth, fits, offset, bounded, path => by
      dsimp only [circuitAt, placedCircuit, Circuit.Path] at path
      exact fun label =>
        if label.val < offset + 2 ^ remaining then
          pathTableAt left (depth + 1) (by omega) offset (left_bound bounded) path.2.1 label
        else
          pathTableAt right (depth + 1) (by omega) (offset + 2 ^ remaining)
            (right_bound bounded) path.2.2.2.1 label

variable (native : Fin (2 ^ width) → Value →
  UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)

private lemma native_seq_trace
    (first second : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum) :
    (first.seq second).eventTrace operations services =
      first.eventTrace operations services ++ second.eventTrace operations services := rfl

private lemma native_seq_depth
    (first second : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum) :
    (first.seq second).eventDepth operations services =
      .seq (first.eventDepth operations services) (second.eventDepth operations services) := rfl

/-- A table agreeing on the visited interval supplies the exact event order and dependencies. -/
lemma circuitAt_resources_eq_table
    (rowTrace : ∀ label path, (callback label).eventTrace path =
      (native label (pathWord label path)).eventTrace operations services)
    (rowDepth : ∀ label path, (callback label).eventDepth path =
      (native label (pathWord label path)).eventDepth operations services)
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width)
    (path : (frame.circuitAt physical sameWires callback tree depth fits offset bounded).Path)
    (table : Fin (2 ^ width) → Value)
    (agrees : ∀ label, offset ≤ label.val → label.val < offset + 2 ^ remaining →
      table label = frame.pathTableAt physical sameWires callback pathWord idleWord
        tree depth fits offset bounded path label) :
    (frame.circuitAt physical sameWires callback tree depth fits offset bounded).eventTrace path =
        (frame.programAt physical oracles (fun label => native label (table label))
          tree depth fits offset bounded).eventTrace operations services ∧
      (frame.circuitAt physical sameWires callback tree depth fits offset bounded).eventDepth path =
        (frame.programAt physical oracles (fun label => native label (table label))
          tree depth fits offset bounded).eventDepth operations services := by
  induction tree generalizing depth offset with
  | skip => exact ⟨rfl, rfl⟩
  | leaf =>
    let label : Fin (2 ^ width) := ⟨offset, by
      have limit := bounded
      simp only [pow_zero] at limit
      omega⟩
    have inside : label.val < offset + 2 ^ 0 := by
      change offset < offset + 1
      exact Nat.lt_succ_self offset
    have same := agrees label (Nat.le_refl offset) inside
    change table label = pathWord label path at same
    constructor
    · change (callback label).eventTrace path =
        (native label (table label)).eventTrace operations services
      rw [same]
      exact rowTrace label path
    · change (callback label).eventDepth path =
        (native label (table label)).eventDepth operations services
      rw [same]
      exact rowDepth label path
  | @fork remaining left right ihLeft ihRight =>
    dsimp only [circuitAt, placedCircuit, Circuit.Path] at path
    have sameLeft (label : Fin (2 ^ width)) (lo : offset ≤ label.val)
        (hi : label.val < offset + 2 ^ remaining) :
        table label = frame.pathTableAt physical sameWires callback pathWord idleWord
          left (depth + 1) (by omega) offset (left_bound bounded) path.2.1 label := by
      have upper : label.val < offset + 2 ^ (remaining + 1) := by
        rw [pow_succ]
        omega
      simpa only [pathTableAt, id_eq, ite_eq_left hi] using agrees label lo upper
    have sameRight (label : Fin (2 ^ width)) (lo : offset + 2 ^ remaining ≤ label.val)
        (hi : label.val < offset + 2 ^ remaining + 2 ^ remaining) :
        table label = frame.pathTableAt physical sameWires callback pathWord idleWord
          right (depth + 1) (by omega) (offset + 2 ^ remaining)
            (right_bound bounded) path.2.2.2.1 label := by
      have upper : label.val < offset + 2 ^ (remaining + 1) := by
        rw [pow_succ]
        omega
      simpa only [pathTableAt, id_eq, ite_eq_right (Nat.not_lt.mpr lo)] using
        agrees label (by omega) upper
    have leftResources := ihLeft (depth + 1) (by omega) offset (left_bound bounded)
      path.2.1 sameLeft
    have rightResources := ihRight (depth + 1) (by omega) (offset + 2 ^ remaining)
      (right_bound bounded) path.2.2.2.1 sameRight
    constructor
    · simp only [circuitAt, placedCircuit, Circuit.eventTrace, programAt,
        native_seq_trace, unitaryOfEqualWires_trace]
      rw [leftResources.1, rightResources.1]
    · simp only [circuitAt, placedCircuit, Circuit.eventDepth, programAt,
        native_seq_depth, unitaryOfEqualWires_depth]
      rw [leftResources.2, rightResources.2]

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
