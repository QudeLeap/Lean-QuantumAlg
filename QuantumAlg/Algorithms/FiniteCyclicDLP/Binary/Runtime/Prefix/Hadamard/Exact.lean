/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.Hadamard.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Record
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical

/-! # Exact count of the actually selected low Hadamards, independent of stored idle arms -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution Gate.ClassicalMask ClassicalWorkspace

noncomputable section

variable {oracles : OracleModel} {width : Nat}

private def selectedH : {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx → Nat
  | _, .empty _, _ => 0
  | _, .leaf input _ _, store => (input.isSet store).toNat
  | _, @Tree.pair left right separate first later, store =>
      selectedH first ((ContextEmbedding.alongUnion left right separate).store store).1 +
        selectedH later ((ContextEmbedding.alongUnionRight left right separate).store store).1

private lemma selectedH_trace {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ store : Store ctx,
      (layerCode (oracles := oracles) (width := width) tree).eventTrace
        (treePath (oracles := oracles) (width := width) tree store) =
        List.replicate (selectedH tree store) prefixHEvent := by
  induction tree with
  | empty _ => intro store; rfl
  | leaf input wire qubit =>
    intro store
    cases input with
    | bit input =>
      by_cases live : (store.read input).toBool = true
      · simp only [treePath, prefixGateRecord, Circuit.ifBitStoreRecord, live, ite_true,
          selectedH, Selector.isSet, Bool.toNat_true]
        rfl
      · have idle := Bool.eq_false_of_not_eq_true live
        simp only [treePath, prefixGateRecord, Circuit.ifBitStoreRecord, idle, ite_false,
          Bool.false_eq_true, selectedH, Selector.isSet, Bool.toNat_false]
        rfl
    | outcome input =>
      by_cases live : (store.read input).toFin = 1
      · simp only [treePath, Circuit.conditionalStoreRecord, live, decide_true, ite_true,
          selectedH, Selector.isSet, Bool.toNat_true]
        rfl
      · simp only [treePath, Circuit.conditionalStoreRecord, live, decide_false, ite_false,
          Bool.false_eq_true, selectedH, Selector.isSet, Bool.toNat_false]
        rfl
  | @pair left right separate first later firstTrace restTrace =>
    intro store
    let start := ((ContextEmbedding.alongUnion left right separate).store store).1
    let tail := ((ContextEmbedding.alongUnionRight left right separate).store store).1
    let join := ClassicalOracleModel.ServiceJoin.emptyJoin
    let gates := AlgorithmGate.Ratio.model 1 width
    change ((layerCode (oracles := oracles) (width := width) first).eventTrace
        (treePath first start)).map (Resource.Event.serviceQuantumLeft join gates oracles
          BitWord.model) ++
      ((layerCode (oracles := oracles) (width := width) later).eventTrace
        (treePath later tail)).map (Resource.Event.serviceQuantumRight join gates oracles
          BitWord.model) = _
    rw [firstTrace start, restTrace tail, List.map_replicate, List.map_replicate]
    change List.replicate (selectedH first start) prefixHEvent ++
      List.replicate (selectedH later tail) prefixHEvent =
      List.replicate (selectedH first start + selectedH later tail)
        (prefixHEvent (oracles := oracles) (width := width))
    exact (List.replicate_add _ _ _).symm

private def leafSelected {ctx : RuntimeCtx .quantum} (leaf : Leaf)
    (present : leaf.entries ⊆ ctx.entries) (store : Store ctx) : Nat :=
  (leaf.form.test (store.read (.storage (Leaf.placedStorage leaf present)))).toNat

private def leafTally {ctx : RuntimeCtx .quantum} (store : Store ctx) :
    (leaves : List Leaf) → (∀ leaf ∈ leaves, leaf.entries ⊆ ctx.entries) → Nat
  | [], _ => 0
  | head :: tail, present =>
    leafSelected head (present head List.mem_cons_self) store +
      leafTally store tail (fun leaf h => present leaf (List.mem_cons_of_mem head h))

private lemma leafSelected_embedding {localCtx caller : RuntimeCtx .quantum}
    (leaf : Leaf) (move : ContextEmbedding localCtx caller)
    (keys : move.keys = Function.Embedding.refl _) (localPresent : leaf.entries ⊆ localCtx.entries)
    (callerPresent : leaf.entries ⊆ caller.entries) (store : Store caller) :
    leafSelected leaf localPresent (move.store store).1 = leafSelected leaf callerPresent store :=
  congrArg (fun value => (leaf.form.test value).toNat) (by
    have carried := move.contextEmbedding_input_read (move.store store).1 (move.store store).2
      (.storage (Leaf.placedStorage leaf localPresent))
    rw [Equiv.symm_apply_apply, Leaf.placedInput_lift leaf move keys localPresent callerPresent]
      at carried
    exact carried.symm)

private lemma leafTally_embedding {localCtx caller : RuntimeCtx .quantum}
    (move : ContextEmbedding localCtx caller)
    (keys : move.keys = Function.Embedding.refl _) (store : Store caller)
    (leaves : List Leaf) (localPresent : ∀ leaf ∈ leaves, leaf.entries ⊆ localCtx.entries)
    (callerPresent : ∀ leaf ∈ leaves, leaf.entries ⊆ caller.entries) :
    leafTally (move.store store).1 leaves localPresent = leafTally store leaves callerPresent := by
  induction leaves with
  | nil => rfl
  | cons head tail ih =>
    exact congrArg₂ Nat.add (leafSelected_embedding head move keys _ _ store) (ih _ _)

private lemma leafSelected_tree (leaf : Leaf) (store : Store leaf.context) :
    selectedH leaf.tree store = leafSelected leaf (fun _ member => member) store := by
  have present : leaf.entries ⊆ leaf.context.entries := fun _ member => member
  have same : leaf.input = .storage (Leaf.placedStorage leaf present) := by
    apply congrArg CInputRef.storage
    exact CStorageRef.storageRef_eq_of_key _ _ rfl
  change ((leaf.form.select leaf.input).isSet store).toNat =
    (leaf.form.test (store.read (.storage (Leaf.placedStorage leaf present)))).toNat
  rw [Selector.Form.select_isSet, same]

private lemma partition_selectedH (leaves : List Leaf) (frame : RuntimeCtx .quantum) :
    ∀ (keys : ((partitionEntries leaves frame).map RuntimeEntry.key).Nodup)
      (wires : (((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
        QuantumWire.identity).Nodup)
      (store : Store (partitionContext leaves frame keys wires)),
      selectedH (partitionTree leaves frame keys wires) store =
        leafTally store leaves (partitionPresent leaves frame keys wires) := by
  induction leaves with
  | nil => intros; rfl
  | cons leaf leaves ih =>
    intro keys wires store
    have keyParts : (leaf.context.keys ++
        (partitionEntries leaves frame).map RuntimeEntry.key).Nodup := by
      simpa only [partitionEntries, List.flatMap_cons, List.append_assoc, List.map_append,
        Leaf.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using keys
    have wireParts : (leaf.context.physicalIdx ++
        ((partitionEntries leaves frame).flatMap RuntimeEntry.quantumWires).map
          QuantumWire.identity).Nodup := by
      simpa only [partitionEntries, List.flatMap_cons, List.append_assoc, List.flatMap_append,
        List.map_append, Leaf.context, RuntimeCtx.ofEntries, RuntimeCtx.physicalIdx,
        RuntimeCtx.quantumWires] using wires
    let tailKeys := (List.nodup_append'.mp keyParts).2.1
    let tailWires := (List.nodup_append'.mp wireParts).2.1
    let tailContext := partitionContext leaves frame tailKeys tailWires
    have separate : RuntimeCtx.StorageDisjoint leaf.context tailContext := by
      apply (RuntimeCtx.storageDisjoint_iff_listDisjoint leaf.context tailContext).mpr
      exact ⟨(List.nodup_append'.mp keyParts).2.2, (List.nodup_append'.mp wireParts).2.2⟩
    let first := ContextEmbedding.alongUnion leaf.context tailContext separate
    let later := ContextEmbedding.alongUnionRight leaf.context tailContext separate
    change selectedH leaf.tree (first.store store).1 +
      selectedH (partitionTree leaves frame tailKeys tailWires) (later.store store).1 = _
    refine congrArg₂ Nat.add ?_ ?_
    · exact (leafSelected_tree leaf (first.store store).1).trans
        (leafSelected_embedding leaf first rfl _ _ store)
    · exact (ih tailKeys tailWires (later.store store).1).trans
        (leafTally_embedding later rfl store leaves _ _)

private lemma leafTally_ofFn {ctx : RuntimeCtx .quantum} (store : Store ctx)
    {count : Nat} (leaf : Fin count → Leaf)
    (present : ∀ member ∈ List.ofFn leaf, member.entries ⊆ ctx.entries) :
    leafTally store (List.ofFn leaf) present =
      ∑ index, leafSelected (leaf index) (present (leaf index) (List.mem_ofFn.mpr ⟨index, rfl⟩))
        store := by
  induction count with
  | zero => simp only [List.ofFn_zero, leafTally, Finset.univ_eq_empty, Finset.sum_empty]
  | succ count ih =>
    simp only [List.ofFn_succ, leafTally, Fin.sum_univ_succ]
    exact congrArg (fun size => leafSelected (leaf 0) _ store + size)
      (ih (fun index => leaf index.succ) (fun item member =>
        present item (by
          rw [List.ofFn_succ]
          exact List.mem_cons_of_mem (leaf 0) member)))

/-- The actual low-H code counts exactly the true bits in its existing owned partition. -/
lemma PrefixHadamards.record_singleQubit {ctx : RuntimeCtx .quantum} {count : Nat}
    (layer : PrefixHadamards ctx count) (store : Store ctx) :
    ResourcePool.count (prefixHEvent (oracles := oracles) (width := width))
      ((layer.circuit (oracles := oracles) (width := width)).resourcePool
        (layer.record (oracles := oracles) (width := width) store).2) =
      ∑ index : Fin count, (store.read
        (.storage (workspaceBit layer.cells index).toCStorageRef)).toBool.toNat := by
  let leaves := allocatedLeaves layer.target layer.cells
  let frame := allocatedFrame layer.target layer.cells
  let covers := allocatedPartition_covers layer.target layer.cells layer.distinct
  let keys := (covers.map RuntimeEntry.key).nodup_iff.mpr layer.target.slicedContext.keysNodup
  let wires := (((covers.flatMap_right RuntimeEntry.quantumWires).map
    QuantumWire.identity).nodup_iff.mpr layer.target.slicedContext.identitiesNodup)
  let place := layerPlacement layer
  let viewed := layer.target.sliceView.store store
  let tree := allocatedTree layer.target layer.cells layer.distinct
  let native := layerCode (oracles := oracles) (width := width) tree
  let actual := (place.store viewed).1
  have trace := selectedH_trace (oracles := oracles) (width := width) tree actual
  change ResourcePool.count _ (native.resourcePool (treePath tree actual)) = _
  unfold Circuit.resourcePool
  rw [trace, ResourcePool.ofList_replicate, ResourcePool.count_scale,
    ResourcePool.count_singleton_self, Nat.mul_one]
  have counts := partition_selectedH leaves frame keys wires actual
  change selectedH tree actual = _ at counts
  have present (item : Leaf) (member : item ∈ leaves) :
      item.entries ⊆ layer.target.slicedContext.entries := fun entry placed =>
    allocatedLeaves_entries_present layer.target layer.cells
      (List.mem_flatMap.mpr ⟨item, member, placed⟩)
  refine counts.trans ((leafTally_embedding place rfl viewed leaves
    (partitionPresent leaves frame keys wires) present).trans ?_)
  have listed := leafTally_ofFn viewed (allocatedLeaf layer.target layer.cells) present
  refine listed.trans ?_
  apply Finset.sum_congr rfl
  intro index _
  let leaf := allocatedLeaf layer.target layer.cells index
  let present := allocatedLeaf_entries_present layer.target layer.cells index
  let source := (workspaceBit layer.cells index).toCStorageRef
  have sameInput : Leaf.placedStorage leaf present = layer.target.sliceView.storage source :=
    CStorageRef.storageRef_eq_of_key _ _ rfl
  change leafSelected leaf present viewed = (store.read (.storage source)).toBool.toNat
  unfold leafSelected
  exact congrArg Bool.toNat
    (ownedView_test layer.target.sliceView leaf.form (Leaf.placedStorage leaf present) source
      sameInput store)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
