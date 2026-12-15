/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Leaf
public import QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
public import QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-!
# Fixed parallel mask trees from complete actual entry partitions

Each paired leaf owns its actual copied-bit entry and its actual one-wire owned
entry. The final empty tree retains the full supplied spectator frame. Complete
entry permutation, including ownership and shape, supplies both forms of
disjointness. The existing strict owned scope and embedding execute this tree;
no input value constructs code and no quantum system is added or removed.
-/

namespace QuantumAlg.Gate.ClassicalMask

/-- All paired entries followed by every remaining actual spectator entry. -/
public def partitionEntries (leaves : List Leaf) (frame : RuntimeCtx .quantum) :
    List (RuntimeEntry .quantum) :=
  leaves.flatMap Leaf.entries ++ frame.entries

private def partitionContext (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
    (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (partitionEntries leaves frame) keys physical

private def partitionTree :
    (leaves : List Leaf) → (frame : RuntimeCtx .quantum) →
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup) →
    (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) → Tree (partitionContext leaves frame keys physical)
  | [], frame, _, _ => .empty frame
  | leaf :: leaves, frame, keys, physical => by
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
      let tailContext := partitionContext leaves frame tailKeys tailPhysical
      have separate : RuntimeCtx.StorageDisjoint leaf.context tailContext := by
        apply (RuntimeCtx.storageDisjoint_iff_listDisjoint leaf.context tailContext).mpr
        exact ⟨(List.nodup_append'.mp keyParts).2.2,
          (List.nodup_append'.mp physicalParts).2.2⟩
      exact .pair separate leaf.tree (partitionTree leaves frame tailKeys tailPhysical)

private lemma partitionTree_width (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
    (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    (partitionTree leaves frame keys physical).width = leaves.length := by
  induction leaves with
  | nil => rfl
  | cons leaf leaves ih =>
      simp only [partitionTree, Tree.width, Leaf.tree, List.length_cons, ih]
      omega

/-- The literal tree for an actual complete entry permutation, with all spectators retained. -/
public def treeFromPartition {viewed : RuntimeCtx .quantum}
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm viewed.entries) :
    Tree (RuntimeCtx.ofEntries (partitionEntries leaves frame)
      ((covers.map RuntimeEntry.key).nodup_iff.mpr viewed.keysNodup)
      (((covers.flatMap_right RuntimeEntry.quantumWires).map QuantumWire.identity).nodup_iff.mpr
        viewed.identitiesNodup)) :=
  partitionTree leaves frame _ _

/-- The empty spectator frame branch contributes no extra correction leaf. -/
public lemma maskPartition_tree_width {viewed : RuntimeCtx .quantum}
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm viewed.entries) :
    (treeFromPartition leaves frame covers).width = leaves.length :=
  partitionTree_width leaves frame _ _

/-- Use the existing strict owned-layout scope and actual entry-permutation embedding. -/
public noncomputable def partitionCode {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed)
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm viewed.entries)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) original original false :=
  .ownedLayoutView view
    (.embed (ContextEmbedding.alongPermutation covers)
      ((treeFromPartition leaves frame covers).code oracles operations services))

end QuantumAlg.Gate.ClassicalMask
