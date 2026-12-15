/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Assembly
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition

/-! # Every original result cell and marker is present in the fixed group tree -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))

private def groupedOriginalLeaves (keys : List (Key output)) : List Leaf :=
  keys.flatMap fun key => groupLeaves physical sameWires target output key.val

private lemma groupEntries_in_tree (keys : List (Key output)) (key : Key output)
    (present : key ∈ keys) :
    (resultCellGroupContext physical sameWires target output key.val).entries ⊆
      groupedEntries physical sameWires target output keys := by
  rw [groupedEntries_eq]
  intro entry inGroup
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨key, present, inGroup⟩)

private lemma groupedOriginalLeaves_present (keys : List (Key output)) :
    ∀ leaf ∈ groupedOriginalLeaves physical sameWires target output keys,
      leaf.entries ⊆ groupedEntries physical sameWires target output keys := by
  intro leaf member
  obtain ⟨key, inKeys, inGroup⟩ := List.mem_flatMap.mp member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp inGroup
  intro entry inLeaf
  exact groupEntries_in_tree physical sameWires target output keys key inKeys
    (memberLeaf_in_group physical sameWires target output key.val index inLeaf)

private lemma nativeProductWith_append {caller : RuntimeCtx .quantum} {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store caller) (left right : List Leaf) :
    ∀ (present : ∀ leaf ∈ left ++ right, leaf.entries ⊆ caller.entries),
      nativeProductWith Gate.XOp environment store (left ++ right) present =
        nativeProductWith Gate.XOp environment store right
          (fun leaf member => present leaf (List.mem_append_right left member)) *
        nativeProductWith Gate.XOp environment store left
          (fun leaf member => present leaf (List.mem_append_left right member)) := by
  induction left with
  | nil =>
      intro present
      change (nativeProductWith Gate.XOp environment store right _) = _ * 1
      rw [mul_one]
  | cons first rest previous =>
      intro present
      simp only [List.cons_append, nativeProductWith]
      rw [previous, mul_assoc]

end

end QuantumAlg.EncodedBit.WindowLookup
