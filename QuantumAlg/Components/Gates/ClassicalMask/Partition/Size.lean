/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Partition
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Native
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-!
# Static size of complete physical mask partitions

Every correction contributes its two fixed arms and one parallel node.
The final spectator identity and the actual embedding and owned-layout nodes
also count, including for an empty correction width.
-/

namespace QuantumAlg.Gate.ClassicalMask

noncomputable section

private lemma leaf_code_size (leaf : Leaf)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (leaf.tree.code oracles operations services).size = 5 :=
  Selector.native_size (leaf.form.select leaf.input) Gate.XOp leaf.wirePosition
    (Leaf.maskLeaf_wire_dimension leaf) oracles operations services

private lemma partitionTree_code_size (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
    (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ((partitionTree leaves frame keys physical).code oracles operations services).size =
      6 * leaves.length + 1 := by
  induction leaves generalizing services with
  | nil => rfl
  | cons leaf leaves ih =>
      have keyParts : (leaf.context.keys ++
          (partitionEntries leaves frame).map RuntimeEntry.key).Nodup := by
        simpa only [partitionEntries, List.flatMap_cons, List.append_assoc, List.map_append,
          Leaf.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using keys
      have physicalParts : (leaf.context.physicalIdx ++
          ((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
            QuantumWire.identity).Nodup := by
        simpa only [partitionEntries, List.flatMap_cons, List.append_assoc,
          List.flatMap_append, List.map_append, Leaf.context, RuntimeCtx.ofEntries,
          RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires] using physical
      have tailKeys := (List.nodup_append'.mp keyParts).2.1
      have tailPhysical := (List.nodup_append'.mp physicalParts).2.1
      change 1 + (leaf.tree.code oracles operations services).size +
        ((partitionTree leaves frame tailKeys tailPhysical).code
          oracles operations .empty).size = 6 * (leaves.length + 1) + 1
      rw [leaf_code_size, ih]
      omega

/-- The complete parallel tree includes all fixed arms and its final spectator identity. -/
public lemma maskPartition_tree_code_size {viewed : RuntimeCtx .quantum}
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm viewed.entries)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ((treeFromPartition leaves frame covers).code oracles operations services).size =
      6 * leaves.length + 1 :=
  partitionTree_code_size leaves frame _ _ oracles operations services

/-- Both actual placement wrappers contribute in addition to the complete partition tree. -/
public lemma maskPartition_code_size {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed)
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm viewed.entries)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (partitionCode view leaves frame covers oracles operations services).size =
      6 * leaves.length + 3 := by
  simp only [partitionCode, Circuit.circuit_ownedLayoutView_size,
    Circuit.circuit_embed_size, maskPartition_tree_code_size]
  omega

end

end QuantumAlg.Gate.ClassicalMask
