/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhysicalWord
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Interval flags and selected control wires retain their original caller identities -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

variable {ctx caller : RuntimeCtx .quantum}

/-- A placed read of a saved flag is determined by the actual original storage key. -/
lemma projectedStorage_read (placement : ContextEmbedding ctx caller) {shape : CShape}
    (localRef : CStorageRef ctx shape) (originalRef : CStorageRef caller shape)
    (same : placement.keys localRef.key = originalRef.key) (store : Store caller) :
    (placement.store store).1.read (.storage localRef) = store.read (.storage originalRef) := by
  let placed := ContextPermutation.storage placement.covers
    (ContextUnion.storageLeft placement.separate
      (ContextRelabeling.storage placement.keys placement.physical localRef))
  have read := placement.contextEmbedding_input_read
    (placement.store store).1 (placement.store store).2 (.storage localRef)
  have actual : placed = originalRef :=
    CStorageRef.storageRef_eq_of_key _ _ same
  change (placement.store.symm ((placement.store store).1, (placement.store store).2)).read
      (.storage placed) = _ at read
  rw [Prod.mk.eta, Equiv.symm_apply_apply, actual] at read
  exact read.symm

private abbrev KeyedFlags (store : Store ctx) (read : StorageKey → Bool) : Prop :=
  ∀ ref : CStorageRef ctx .bit, (store.read (.storage ref)).toBool = read ref.key

/-- Exact context projection only transports a flag to its declared caller key. -/
lemma keyedFlags_projection (placement : ContextEmbedding ctx caller)
    (store : Store caller) (read : StorageKey → Bool) (agrees : KeyedFlags store read) :
    KeyedFlags (placement.store store).1 (read ∘ placement.keys) := by
  intro ref
  let placed := ContextPermutation.storage placement.covers
    (ContextUnion.storageLeft placement.separate
      (ContextRelabeling.storage placement.keys placement.physical ref))
  exact (congrArg CShape.Value.toBool
    (projectedStorage_read placement ref placed rfl store)).trans (agrees placed)

/-- Physical regrouping reads the exact saved flag named by the selected interval leaf. -/
lemma IntervalGroup.flag_read (group : IntervalGroup) (leaf : Gate.ClassicalMask.Leaf)
    (present : leaf ∈ group.left ++ group.right)
    (placement : ContextEmbedding group.context caller)
    (source : CStorageRef caller .bit) (same : placement.keys leaf.inputKey = source.key)
    (store : Store caller) :
    (placement.store store).1.read (group.flag leaf present) = store.read (.storage source) := by
  unfold IntervalGroup.flag
  apply projectedStorage_read placement _ source same

/-- An addressed selected gate keeps the same ordered logical wire identities after placement. -/
lemma Interval.addressedCnot_wirePair (node : Interval ctx)
    (left : Fin node.leftWidth) (right : Fin node.rightWidth) :
    (node.addressedCnot left right).wirePair =
      ((node.physical.toQuantum.wire (node.left left).wire).identity,
        (node.physical.toQuantum.wire (node.right right).wire).identity) := by
  unfold AddressedCnot.wirePair Interval.addressedCnot
  rw [wireAtCorrespondingPosition, wireAtCorrespondingPosition]

private lemma left_wire (group : IntervalGroup) (index : Fin group.left.length) :
    group.context.quantumLayout.wire (group.leftPosition index) = (group.left.get index).wire := by
  have wires : group.context.quantumLayout.wires =
      (group.left ++ group.right).map Gate.ClassicalMask.Leaf.wire :=
    group.context.quantumLayout_wires.trans group.context_wires
  have selected := congrArg (fun list : List QuantumWire => list[index.val]?) wires
  have bound : index.val < group.context.systemCount := (group.leftPosition index).isLt
  simp only [QuantumLayout.wires, List.getElem?_ofFn, dite_eq_left bound, List.getElem?_map,
    List.getElem?_append_left index.isLt, List.getElem?_eq_getElem index.isLt] at selected
  exact Option.some.inj selected

private lemma right_wire (group : IntervalGroup) (index : Fin group.right.length) :
    group.context.quantumLayout.wire (group.rightPosition index) = (group.right.get index).wire :=
      by
  have wires : group.context.quantumLayout.wires =
      (group.left ++ group.right).map Gate.ClassicalMask.Leaf.wire :=
    group.context.quantumLayout_wires.trans group.context_wires
  have selected := congrArg
    (fun list : List QuantumWire => list[group.left.length + index.val]?) wires
  have bound : group.left.length + index.val < group.context.systemCount :=
    (group.rightPosition index).isLt
  have later : group.left.length ≤ group.left.length + index.val := Nat.le_add_right _ _
  simp only [QuantumLayout.wires, List.getElem?_ofFn, dite_eq_left bound, List.getElem?_map,
    List.getElem?_append_right later, Nat.add_sub_cancel_left, List.getElem?_eq_getElem index.isLt]
    at selected
  exact Option.some.inj selected

private lemma firstPosition_get (leaves : List Gate.ClassicalMask.Leaf)
    (flags : Fin leaves.length → CInputRef ctx .bit) (store : Store ctx)
    (active : Gate.ClassicalMask.Leaf → Bool)
    (reads : ∀ index, (store.read (flags index)).toBool = active (leaves.get index)) :
    (MaskPair.firstPosition flags store).map leaves.get = leaves.find? active := by
  have matchRead : (fun index => (store.read (flags index)).toBool) = active ∘ leaves.get :=
    funext reads
  rw [MaskPair.firstPosition, MaskPair.leftPositions, matchRead, ← List.find?_map]
  simp only [List.map_ofFn, Function.comp_def, id_eq, List.ofFn_get]

private lemma pairOptions_map {A B C D E F : Type}
    (pickLeft : A → C) (pickRight : B → D) (construct : A → B → E) (observe : E → F)
    (combine : C → D → F)
    (same : ∀ left right, observe (construct left right) =
      combine (pickLeft left) (pickRight right))
    (left : Option A) (right : Option B) :
    (pairOptions construct left right).map observe =
      pairOptions combine (left.map pickLeft) (right.map pickRight) := by
  cases left <;> cases right
  · rfl
  · rfl
  · rfl
  · exact congrArg some (same _ _)

/-- Each real interval selects precisely the original first active wire from each half. -/
lemma IntervalGroup.selectedCnot_wirePair (group : IntervalGroup) (store : Store group.context)
    (active : Gate.ClassicalMask.Leaf → Bool)
    (first : ∀ index, (store.read (group.interval.first index)).toBool =
      active (group.left.get index))
    (second : ∀ index, (store.read (group.interval.second index)).toBool =
      active (group.right.get index)) :
    (group.interval.selectedCnot store).map AddressedCnot.wirePair =
      pairOptions (fun left right => (left.wire.identity, right.wire.identity))
        (group.left.find? active) (group.right.find? active) := by
  let node := group.interval
  let pickLeft (index : Fin node.leftWidth) := group.left.get index
  let pickRight (index : Fin node.rightWidth) := group.right.get index
  let left := MaskPair.firstPosition node.first store
  let right := MaskPair.firstPosition node.second store
  let pair (first second : Gate.ClassicalMask.Leaf) :=
    (first.wire.identity, second.wire.identity)
  have leftRead : left.map pickLeft = group.left.find? active :=
    firstPosition_get group.left node.first store active first
  have rightRead : right.map pickRight = group.right.find? active :=
    firstPosition_get group.right node.second store active second
  have geometry (a : Fin node.leftWidth) (b : Fin node.rightWidth) :
      (node.addressedCnot a b).wirePair = pair (pickLeft a) (pickRight b) := by
    refine (Interval.addressedCnot_wirePair node a b).trans ?_
    rw [QubitLayout.toQuantum_wire, QubitLayout.toQuantum_wire]
    change ((group.context.quantumLayout.wire (group.leftPosition a)).identity,
      (group.context.quantumLayout.wire (group.rightPosition b)).identity) =
      ((group.left.get a).wire.identity, (group.right.get b).wire.identity)
    exact congrArg₂ Prod.mk (congrArg QuantumWire.identity (left_wire group a))
      (congrArg QuantumWire.identity (right_wire group b))
  have observe := pairOptions_map pickLeft pickRight _ _ pair geometry left right
  rw [leftRead, rightRead] at observe
  exact observe

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
