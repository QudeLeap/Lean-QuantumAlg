/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Program
import all QuantumAlg.Core.Execution.Context.Embedding.Union

/-!
# Actual measurement-cell reads through every physical correction split

The real grouping store retains each original measured value. Both actual
union views used by the parallel Tree preserve that same read. Consequently
every real correction leaf selects its fixed operator using its original
measurement cell, with no copied value or independent selector certificate.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

/-- An internal observation of actual original cells in any complete physical subframe. -/
def ReadsOriginalCells (count : Nat) {ctx : RuntimeCtx .quantum}
    (localStore : Store ctx) (original : Store (Parallel.context count)) : Prop :=
  ∀ (ref : CStorageRef ctx (.finite 2)) (block : Fin count) (side : Fin 2),
    ref.key = (Block.cell count block side).key →
      localStore.read (.storage ref) = original.read (.storage (Block.cell count block side))

/-- The actual grouping view produces the cell-read invariant for every original Store. -/
lemma readsOriginalCells_view (count : Nat) (original : Store (Parallel.context count)) :
    ReadsOriginalCells count ((view count).store original) original := by
  intro ref block side same
  have actual : ref = (view count).storage (Block.cell count block side) :=
    CStorageRef.storageRef_eq_of_key _ _ same
  rw [actual, QuantumLayoutView.store_read]

private def placedCell {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (ref : CStorageRef localCtx (.finite 2)) :
    CStorageRef caller (.finite 2) :=
  ContextPermutation.storage placement.covers
    (ContextUnion.storageLeft placement.separate
      (ContextRelabeling.storage placement.keys placement.physical ref))

private lemma placedCell_read {localCtx caller : RuntimeCtx .quantum}
    (placement : ContextEmbedding localCtx caller) (store : Store caller)
    (ref : CStorageRef localCtx (.finite 2)) :
    (placement.store store).1.read (.storage ref) =
      store.read (.storage (placedCell placement ref)) :=
  (placement.split_local_read store (.storage ref)).symm

/-- The real left-child split keeps every original measured cell in that physical child. -/
lemma readsOriginalCells_left (count : Nat) {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right)
    (store : Store (left.disjointUnion right separate))
    (original : Store (Parallel.context count)) (actual : ReadsOriginalCells count store original) :
    ReadsOriginalCells count
      ((ContextEmbedding.alongUnion left right separate).store store).1 original := by
  intro ref block side same
  rw [placedCell_read]
  exact actual (placedCell (ContextEmbedding.alongUnion left right separate) ref) block side same

/-- The real right-child split retains its original measured cells without copying them. -/
lemma readsOriginalCells_right (count : Nat) {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right)
    (store : Store (left.disjointUnion right separate))
    (original : Store (Parallel.context count)) (actual : ReadsOriginalCells count store original) :
    ReadsOriginalCells count
      ((ContextEmbedding.alongUnionRight left right separate).store store).1 original := by
  intro ref block side same
  rw [placedCell_read]
  exact actual (placedCell (ContextEmbedding.alongUnionRight left right separate) ref)
    block side same

/-- Each actual leaf's full path is selected by its original finite-two measurement cell. -/
lemma block_selectedPath (count : Nat) (block : Fin count) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (localStore : Store (Block.context count block)) (original : Store (Parallel.context count))
    (actual : ReadsOriginalCells count localStore original) :
    Tree.nativeSelectedPath operator oracles operations (Block.tree count block side)
        services localStore =
      (if decide ((original.read (.storage (Block.cell count block side))).toFin = 1)
        then Sum.inl () else Sum.inr ()) := by
  change (if decide ((localStore.read (.storage (Block.input count block side))).toFin = 1)
    then Sum.inl () else Sum.inr ()) = _
  rw [actual (Block.input count block side) block side (Block.input_key count block side)]

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
