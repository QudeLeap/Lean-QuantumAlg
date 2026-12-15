/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context.LayoutView.Atomization

public import QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
public import QuantumAlg.Components.Gates.ClassicalMask.Operator.Transport
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Transport
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Context.Embedding.Selection
import all QuantumAlg.Core.Execution.Context.Relabeling.References
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-!
# Actual partition trees as ordered native physical X masks

The existing leaf list supplies both the original typed cell entries and complete
physical wire records. Its independent mathematical product uses native X at
those wires, conditioned on those actual stored operands. The real partition tree
has this operator on the complete context, including every spectator entry.
The list order is retained; no bit is discarded or assumed zero.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

namespace Leaf

variable {ctx localCtx caller : RuntimeCtx .quantum}

private def placedStorage (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries) :
    CStorageRef ctx leaf.form.shape where
  key := leaf.inputKey
  role := leaf.inputRole
  slot := ContextPermutation.slotOfMem (present (by simp [entries]))

private lemma placedPosition_exists (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries) :
    ∃ position : Fin ctx.systemCount, ctx.quantumLayout.wire position = leaf.wire := by
  let entry := QuantumLayoutView.single leaf.wireRole leaf.wireKey leaf.wire
  have entryPresent : entry ∈ ctx.entries := present (by simp [entries, entry])
  have wirePresent : leaf.wire ∈ ctx.quantumWires := by
    apply List.mem_flatMap.mpr
    exact ⟨entry, entryPresent, by simp [entry, QuantumLayoutView.single_wires]⟩
  rw [← RuntimeCtx.quantumLayout_wires, QuantumLayout.wires, List.mem_ofFn] at wirePresent
  exact wirePresent

private def placedPosition (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries) :
    Fin ctx.systemCount :=
  (placedPosition_exists leaf present).choose

private lemma placedPosition_wire (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries) :
    ctx.quantumLayout.wire (placedPosition leaf present) = leaf.wire :=
  (placedPosition_exists leaf present).choose_spec

/-- Native X or identity on the same full physical wire, reading its actual typed cell. -/
public def nativeOperator (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  if leaf.form.test (store.read (.storage (placedStorage leaf present))) then
    (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (placedPosition leaf present)
      ((congrArg QuantumWire.dimension (placedPosition_wire leaf present)).trans leaf.qubit)).matrix
        environment
  else 1

/-- Native gate or identity on the same full physical wire, reading its actual typed cell. -/
def nativeOperatorWith (leaf : Leaf) (gate : UnitaryOperator (Qubits 1))
    (present : leaf.entries ⊆ ctx.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  if leaf.form.test (store.read (.storage (placedStorage leaf present))) then
    (Gate.singleQubitAt ctx.quantumLayout oracles gate (placedPosition leaf present)
      ((congrArg QuantumWire.dimension (placedPosition_wire leaf present)).trans leaf.qubit)).matrix
        environment
  else 1

/-- Identify the native specification at any explicitly named identical cell and physical wire. -/
public lemma maskLeaf_nativeOperator_at (leaf : Leaf) (present : leaf.entries ⊆ ctx.entries)
    (input : CStorageRef ctx leaf.form.shape) (sameKey : input.key = leaf.inputKey)
    (position : Fin ctx.systemCount) (sameWire : ctx.quantumLayout.wire position = leaf.wire)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    leaf.nativeOperator present environment store =
      if leaf.form.test (store.read (.storage input)) then
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp position
          ((congrArg QuantumWire.dimension sameWire).trans leaf.qubit)).matrix environment
      else 1 := by
  have inputSame : placedStorage leaf present = input :=
    CStorageRef.storageRef_eq_of_key _ _ sameKey.symm
  have positionSame : placedPosition leaf present = position :=
    ctx.quantumLayout.position_eq_of_identity_eq
      (congrArg QuantumWire.identity ((placedPosition_wire leaf present).trans sameWire.symm))
  simp only [nativeOperator, inputSame, positionSame]

private lemma placedInput_lift (leaf : Leaf) (placement : ContextEmbedding localCtx caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (localPresent : leaf.entries ⊆ localCtx.entries)
    (callerPresent : leaf.entries ⊆ caller.entries) :
    placement.input (.storage (placedStorage leaf localPresent)) =
      .storage (placedStorage leaf callerPresent) := by
  change CInputRef.storage _ = CInputRef.storage _
  apply congrArg CInputRef.storage
  apply CStorageRef.storageRef_eq_of_key
  change placement.keys leaf.inputKey = leaf.inputKey
  exact congrArg (fun keys : StorageKey ↪ StorageKey => keys leaf.inputKey) sameKeys

private lemma placedPosition_lift (leaf : Leaf) (placement : ContextEmbedding localCtx caller)
    (samePhysical : placement.physical = Function.Embedding.refl _)
    (localPresent : leaf.entries ⊆ localCtx.entries)
    (callerPresent : leaf.entries ⊆ caller.entries) :
    placement.position (placedPosition leaf localPresent) =
      placedPosition leaf callerPresent := by
  apply caller.quantumLayout.position_eq_of_identity_eq
  have same := placement.contextEmbedding_position_wire (placedPosition leaf localPresent)
  rw [placedPosition_wire, samePhysical] at same
  exact congrArg QuantumWire.identity (same.trans (placedPosition_wire leaf callerPresent).symm)

private lemma nativePositionEq {first second : Fin ctx.systemCount}
    (gate : UnitaryOperator (Qubits 1))
    (same : first = second)
    (firstQubit : (ctx.quantumLayout.wire first).dimension = 2)
    (secondQubit : (ctx.quantumLayout.wire second).dimension = 2)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    (Gate.singleQubitAt ctx.quantumLayout oracles gate first firstQubit).matrix environment =
      (Gate.singleQubitAt ctx.quantumLayout oracles gate second secondQubit).matrix
        environment := by
  cases same
  rfl

private lemma nativeOperator_liftWith (gate : UnitaryOperator (Qubits 1)) (leaf : Leaf)
    (placement : ContextEmbedding localCtx caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (samePhysical : placement.physical = Function.Embedding.refl _)
    (localPresent : leaf.entries ⊆ localCtx.entries)
    (callerPresent : leaf.entries ⊆ caller.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    Tree.liftSelectedOperator placement
        (leaf.nativeOperatorWith gate localPresent environment (placement.store store).1) =
      leaf.nativeOperatorWith gate callerPresent environment store := by
  have sameRead := placement.contextEmbedding_input_read
    (placement.store store).1 (placement.store store).2
    (.storage (placedStorage leaf localPresent))
  rw [Equiv.symm_apply_apply,
    placedInput_lift leaf placement sameKeys localPresent callerPresent] at sameRead
  unfold nativeOperatorWith
  rw [← sameRead]
  split_ifs
  · unfold Tree.liftSelectedOperator
    rw [Gate.singleQubitAt_contextEmbedding_matrix]
    exact nativePositionEq gate
      (placedPosition_lift leaf placement samePhysical localPresent callerPresent) _ _ environment
  · exact Tree.liftSelectedOperator_one placement

private lemma tree_embedded_nativeWith (gate : UnitaryOperator (Qubits 1)) (leaf : Leaf)
    (placement : ContextEmbedding leaf.context caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (samePhysical : placement.physical = Function.Embedding.refl _)
    (present : leaf.entries ⊆ caller.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    Tree.liftSelectedOperator placement
        (Tree.selectedOperatorWith gate environment leaf.tree (placement.store store).1) =
      leaf.nativeOperatorWith gate present environment store := by
  have localPresent : leaf.entries ⊆ leaf.context.entries := fun _ member => member
  have localInput : leaf.input = .storage (placedStorage leaf localPresent) := by
    apply congrArg CInputRef.storage
    exact CStorageRef.storageRef_eq_of_key _ _ rfl
  have localPosition : leaf.wirePosition = placedPosition leaf localPresent := by
    apply leaf.context.quantumLayout.position_eq_of_identity_eq
    exact congrArg QuantumWire.identity
      (leaf.wirePosition_wire.trans (placedPosition_wire leaf localPresent).symm)
  change Tree.liftSelectedOperator placement
    (Tree.selectedOperatorWith gate environment
      (.leaf (leaf.form.select leaf.input) leaf.wirePosition _) _) = _
  unfold nativeOperatorWith Tree.liftSelectedOperator
  rw [Tree.embeddedFormOperatorWith, localInput,
    placedInput_lift leaf placement sameKeys localPresent present]
  split_ifs
  · exact nativePositionEq gate
      ((congrArg placement.position localPosition).trans
        (placedPosition_lift leaf placement samePhysical localPresent present)) _ _ environment
  · rfl

end Leaf

/-- The original ordered leaf list's native mathematical product, with the tail acting last. -/
def nativeProductWith {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (gate : UnitaryOperator (Qubits 1)) (environment : oracles.Interpretation) (store : Store ctx) :
    (leaves : List Leaf) → (∀ leaf ∈ leaves, leaf.entries ⊆ ctx.entries) →
      UnitaryOperator ctx.register
  | [], _ => 1
  | leaf :: leaves, present =>
      nativeProductWith gate environment store leaves
          (fun later member => present later (List.mem_cons_of_mem leaf member)) *
        leaf.nativeOperatorWith gate (present leaf List.mem_cons_self) environment store

/-- The original ordered leaf list's native mathematical product, with the tail acting last. -/
public def nativeProduct {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    (leaves : List Leaf) → (∀ leaf ∈ leaves, leaf.entries ⊆ ctx.entries) →
      UnitaryOperator ctx.register
  | [], _ => 1
  | leaf :: leaves, present =>
      nativeProduct environment store leaves
          (fun later member => present later (List.mem_cons_of_mem leaf member)) *
        leaf.nativeOperator (present leaf List.mem_cons_self) environment store

/-- Specializing the native product at X gives the original native X product. -/
private lemma nativeProductWith_x {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) (leaves : List Leaf) :
    ∀ (present : ∀ leaf ∈ leaves, leaf.entries ⊆ ctx.entries),
      nativeProductWith Gate.XOp environment store leaves present =
        nativeProduct environment store leaves present := by
  induction leaves with
  | nil => intro present; rfl
  | cons leaf leaves ih =>
    intro present
    simp only [nativeProductWith, nativeProduct, ih, Leaf.nativeOperatorWith, Leaf.nativeOperator]

private lemma nativeProduct_liftWith {localCtx caller : RuntimeCtx .quantum}
    (gate : UnitaryOperator (Qubits 1))
    (placement : ContextEmbedding localCtx caller)
    (sameKeys : placement.keys = Function.Embedding.refl _)
    (samePhysical : placement.physical = Function.Embedding.refl _)
    (leaves : List Leaf) (localPresent : ∀ leaf ∈ leaves, leaf.entries ⊆ localCtx.entries)
    (callerPresent : ∀ leaf ∈ leaves, leaf.entries ⊆ caller.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    Tree.liftSelectedOperator placement
        (nativeProductWith gate environment (placement.store store).1 leaves localPresent) =
      nativeProductWith gate environment store leaves callerPresent := by
  revert localPresent callerPresent
  induction leaves with
  | nil =>
      intro localPresent callerPresent
      exact Tree.liftSelectedOperator_one placement
  | cons leaf leaves ih =>
      intro localPresent callerPresent
      simp only [nativeProductWith]
      rw [Tree.liftSelectedOperator_mul,
        ih (fun later member => localPresent later (List.mem_cons_of_mem leaf member))
          (fun later member => callerPresent later (List.mem_cons_of_mem leaf member)),
        Leaf.nativeOperator_liftWith gate leaf placement sameKeys samePhysical
          (localPresent leaf List.mem_cons_self) (callerPresent leaf List.mem_cons_self)]

private lemma partitionPresent (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
    (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    ∀ leaf ∈ leaves, leaf.entries ⊆ (partitionContext leaves frame keys physical).entries := by
  intro leaf member entry inLeaf
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨leaf, member, inLeaf⟩)

private lemma partitionTree_nativeWith (gate : UnitaryOperator (Qubits 1))
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    ∀ (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
      (physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
        QuantumWire.identity).Nodup)
      (store : Store (partitionContext leaves frame keys physical)),
    Tree.selectedOperatorWith gate environment (partitionTree leaves frame keys physical) store =
      nativeProductWith gate environment store leaves
        (partitionPresent leaves frame keys physical) := by
  induction leaves with
  | nil => intro keys physical store; rfl
  | cons leaf leaves ih =>
      intro keys physical store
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
      let tailKeys := (List.nodup_append'.mp keyParts).2.1
      let tailPhysical := (List.nodup_append'.mp physicalParts).2.1
      let tailContext := partitionContext leaves frame tailKeys tailPhysical
      have separate : RuntimeCtx.StorageDisjoint leaf.context tailContext := by
        apply (RuntimeCtx.storageDisjoint_iff_listDisjoint leaf.context tailContext).mpr
        exact ⟨(List.nodup_append'.mp keyParts).2.2,
          (List.nodup_append'.mp physicalParts).2.2⟩
      let left := ContextEmbedding.alongUnion leaf.context tailContext separate
      let right := ContextEmbedding.alongUnionRight leaf.context tailContext separate
      have allPresent : ∀ later ∈ leaf :: leaves,
          later.entries ⊆ (leaf.context.disjointUnion tailContext separate).entries :=
        partitionPresent (leaf :: leaves) frame keys physical
      have tailPresent : ∀ later ∈ leaves,
          later.entries ⊆ (leaf.context.disjointUnion tailContext separate).entries :=
        fun later member => allPresent later (List.mem_cons_of_mem leaf member)
      have combined (unionStore : Store (leaf.context.disjointUnion tailContext separate)) :
          Tree.liftSelectedOperator right
              (Tree.selectedOperatorWith gate environment
                (partitionTree leaves frame tailKeys tailPhysical)
                (right.store unionStore).1) *
            Tree.liftSelectedOperator left
              (Tree.selectedOperatorWith gate environment leaf.tree (left.store unionStore).1) =
            nativeProductWith gate environment unionStore (leaf :: leaves) allPresent := by
        change Tree.liftSelectedOperator right
            (Tree.selectedOperatorWith gate environment
                (partitionTree leaves frame tailKeys tailPhysical)
              (right.store unionStore).1) *
          Tree.liftSelectedOperator left
            (Tree.selectedOperatorWith gate environment leaf.tree (left.store unionStore).1) =
          nativeProductWith gate environment unionStore leaves tailPresent *
            leaf.nativeOperatorWith gate (allPresent leaf List.mem_cons_self) environment unionStore
        rw [ih, nativeProduct_liftWith gate right rfl rfl leaves _ tailPresent environment
          unionStore,
          Leaf.tree_embedded_nativeWith gate leaf left rfl rfl
            (allPresent leaf List.mem_cons_self) environment unionStore]
      exact combined store

/-- The actual complete partition, lifted into its caller, is the ordered native physical mask. -/
private lemma maskPartition_selected_nativeWith {caller : RuntimeCtx .quantum}
    (gate : UnitaryOperator (Qubits 1))
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm caller.entries)
    (present : ∀ leaf ∈ leaves, leaf.entries ⊆ caller.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator.reindex (ContextEmbedding.alongPermutation covers).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.selectedOperatorWith gate environment (treeFromPartition leaves frame covers)
            ((ContextEmbedding.alongPermutation covers).store store).1)
          (1 : UnitaryOperator (ContextEmbedding.alongPermutation covers).frame.register)) =
      nativeProductWith gate environment store leaves present := by
  let keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup :=
    (covers.map RuntimeEntry.key).nodup_iff.mpr caller.keysNodup
  let physical : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup :=
    (((covers.flatMap_right RuntimeEntry.quantumWires).map QuantumWire.identity).nodup_iff.mpr
      caller.identitiesNodup)
  have actualCovers : (partitionContext leaves frame keys physical).entries.Perm caller.entries :=
    covers
  let placement : ContextEmbedding (partitionContext leaves frame keys physical) caller :=
    ContextEmbedding.alongPermutation actualCovers
  change Tree.liftSelectedOperator placement
    (Tree.selectedOperatorWith gate environment (partitionTree leaves frame keys physical)
      (placement.store store).1) = _
  exact (congrArg (Tree.liftSelectedOperator placement)
    (partitionTree_nativeWith gate leaves frame environment keys physical
      (placement.store store).1)).trans
      (nativeProduct_liftWith gate placement rfl rfl leaves _ present environment store)

/-- Actual allocated cells discharge the partition's physical membership conditions. -/
lemma allocatedTree_selected_nativeWith {ctx : RuntimeCtx .quantum} {width : Nat}
    (gate : UnitaryOperator (Qubits 1))
    (target : OwnedTarget ctx width)
    (cells : ClassicalWorkspace.Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store target.slicedContext) :
    UnitaryOperator.reindex
        (ContextEmbedding.alongPermutation
          (allocatedPartition_covers target cells distinct)).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.selectedOperatorWith gate environment (allocatedTree target cells distinct)
            ((ContextEmbedding.alongPermutation
              (allocatedPartition_covers target cells distinct)).store store).1)
          (1 : UnitaryOperator (ContextEmbedding.alongPermutation
            (allocatedPartition_covers target cells distinct)).frame.register)) =
      nativeProductWith gate environment store (allocatedLeaves target cells)
        (fun _ member _ inLeaf => allocatedLeaves_entries_present target cells
          (List.mem_flatMap.mpr ⟨_, member, inLeaf⟩)) :=
  maskPartition_selected_nativeWith gate _ _ _ _ environment store

/-- The actual complete partition, lifted into its caller, is the ordered native physical mask. -/
private lemma maskPartition_selected_native {caller : RuntimeCtx .quantum}
    (leaves : List Leaf) (frame : RuntimeCtx .quantum)
    (covers : (partitionEntries leaves frame).Perm caller.entries)
    (present : ∀ leaf ∈ leaves, leaf.entries ⊆ caller.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator.reindex (ContextEmbedding.alongPermutation covers).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.selectedOperator environment (treeFromPartition leaves frame covers)
            ((ContextEmbedding.alongPermutation covers).store store).1)
          (1 : UnitaryOperator (ContextEmbedding.alongPermutation covers).frame.register)) =
      nativeProduct environment store leaves present := by
  simpa only [Tree.selectedOperatorWith_x, nativeProductWith_x] using
    maskPartition_selected_nativeWith Gate.XOp leaves frame covers present environment store

/-- Actual allocated cells discharge the partition's physical membership conditions. -/
private lemma allocatedTree_selected_native {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width)
    (cells : ClassicalWorkspace.Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store target.slicedContext) :
    UnitaryOperator.reindex
        (ContextEmbedding.alongPermutation
          (allocatedPartition_covers target cells distinct)).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.selectedOperator environment (allocatedTree target cells distinct)
            ((ContextEmbedding.alongPermutation
              (allocatedPartition_covers target cells distinct)).store store).1)
          (1 : UnitaryOperator (ContextEmbedding.alongPermutation
            (allocatedPartition_covers target cells distinct)).frame.register)) =
      nativeProduct environment store (allocatedLeaves target cells)
        (fun _ member _ inLeaf => allocatedLeaves_entries_present target cells
          (List.mem_flatMap.mpr ⟨_, member, inLeaf⟩)) :=
  maskPartition_selected_native _ _ _ _ environment store

end

end QuantumAlg.Gate.ClassicalMask
