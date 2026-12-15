/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.SelectedOperators
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.EmbeddedCnot

/-! # The placed parallel layer is the original word of actually selected native CNOTs -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

private structure AddressedCnot {count : Nat} (layout : QuantumLayout count) where
  control : Fin count
  target : Fin count
  distinct : control ≠ target
  controlQubit : (layout.wire control).dimension = 2
  targetQubit : (layout.wire target).dimension = 2

namespace AddressedCnot

variable {count : Nat} {layout : QuantumLayout count} {oracles : OracleModel}

private def operator (gate : AddressedCnot layout) (environment : oracles.Interpretation) :
    UnitaryOperator layout.register :=
  (Gate.cnotAt layout oracles gate.control gate.target gate.distinct
    gate.controlQubit gate.targetQubit).matrix environment

private def wordOperator (environment : oracles.Interpretation) :
    List (AddressedCnot layout) → UnitaryOperator layout.register
  | [] => 1
  | first :: later => wordOperator environment later * first.operator environment

private lemma wordOperator_append (environment : oracles.Interpretation)
    (first later : List (AddressedCnot layout)) :
    wordOperator environment (first ++ later) =
      wordOperator environment later * wordOperator environment first := by
  induction first with
  | nil =>
      change wordOperator environment later = wordOperator environment later * 1
      exact (mul_one _).symm
  | cons edge rest ih =>
      simp only [List.cons_append, wordOperator, ih, mul_assoc]

variable {localCtx caller : RuntimeCtx .quantum}

private def placed (embedding : ContextEmbedding localCtx caller)
    (gate : AddressedCnot localCtx.quantumLayout) : AddressedCnot caller.quantumLayout where
  control := embedding.position gate.control
  target := embedding.position gate.target
  distinct equal := gate.distinct (embedding.position.injective equal)
  controlQubit := (embedding.contextEmbedding_position_dimension gate.control).trans
    gate.controlQubit
  targetQubit := (embedding.contextEmbedding_position_dimension gate.target).trans gate.targetQubit

private lemma wordOperator_place (environment : oracles.Interpretation)
    (embedding : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (embedding.position index) =
      localCtx.quantumLayout.wire index)
    (original : List (AddressedCnot localCtx.quantumLayout)) :
    wordOperator environment (original.map (placed embedding)) =
      embedding.liftUnitary (wordOperator environment original) := by
  induction original with
  | nil => exact (liftUnitary_one_of_wires embedding keeps).symm
  | cons gate rest ih =>
      simp only [List.map_cons, wordOperator, ih, liftUnitary_mul_of_wires embedding keeps]
      apply congrArg ((embedding.liftUnitary (wordOperator environment rest)) * ·)
      exact (liftUnitary_cnotAt embedding keeps oracles gate.control gate.target gate.distinct
        gate.controlQubit gate.targetQubit environment).symm

private def wirePair (gate : AddressedCnot layout) : Nat × Nat :=
  ((layout.wire gate.control).identity, (layout.wire gate.target).identity)

private lemma wirePair_injective : Function.Injective (wirePair (layout := layout)) := by
  intro first second same
  have controls : first.control = second.control :=
    layout.identityInjective (congrArg Prod.fst same)
  have targets : first.target = second.target :=
    layout.identityInjective (congrArg Prod.snd same)
  cases first
  cases second
  cases controls
  cases targets
  rfl

private lemma placed_wirePair (embedding : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (embedding.position index) =
      localCtx.quantumLayout.wire index)
    (gate : AddressedCnot localCtx.quantumLayout) :
    (gate.placed embedding).wirePair = gate.wirePair := by
  unfold wirePair placed
  rw [keeps gate.control, keeps gate.target]

private lemma list_eq_of_wirePairs (first second : List (AddressedCnot layout))
    (same : first.map wirePair = second.map wirePair) :
    first = second := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons edge rest ih =>
      cases second with
      | nil => simp at same
      | cons other tail =>
          obtain ⟨wire, list⟩ := List.cons.inj same
          rw [wirePair_injective wire, ih tail list]

/-- Ordered identities uniquely determine every complete selected physical CNOT matrix. -/
lemma wordOperator_eq_of_wirePairs (environment : oracles.Interpretation)
    (first second : List (AddressedCnot layout))
    (same : first.map wirePair = second.map wirePair) :
    wordOperator environment first = wordOperator environment second :=
  congrArg (wordOperator environment) (list_eq_of_wirePairs first second same)

end AddressedCnot

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel}

private def Interval.addressedCnot (node : Interval ctx)
    (left : Fin node.leftWidth) (right : Fin node.rightWidth) :
    AddressedCnot ctx.quantumLayout where
  control := positionsOfEqualWires node.physical.toQuantum ctx.quantumLayout node.sameWires
    (node.left left).wire
  target := positionsOfEqualWires node.physical.toQuantum ctx.quantumLayout node.sameWires
    (node.right right).wire
  distinct equal := node.apart left right
    ((positionsOfEqualWires node.physical.toQuantum ctx.quantumLayout node.sameWires).injective
      equal)
  controlQubit := congrArg QuantumWire.dimension (wireAtCorrespondingPosition
    node.physical.toQuantum ctx.quantumLayout node.sameWires (node.left left).wire)
  targetQubit := congrArg QuantumWire.dimension (wireAtCorrespondingPosition
    node.physical.toQuantum ctx.quantumLayout node.sameWires (node.right right).wire)

private def pairOptions {Left Right Result : Type}
    (combine : Left → Right → Result) (left : Option Left) (right : Option Right) :
    Option Result :=
  match left, right with
  | some first, some second => some (combine first second)
  | _, _ => none

private def Interval.selectedCnot (node : Interval ctx) (store : Store ctx) :
    Option (AddressedCnot ctx.quantumLayout) :=
  pairOptions node.addressedCnot (MaskPair.firstPosition node.first store)
    (MaskPair.firstPosition node.second store)

private lemma Interval.operator_eq_word (node : Interval ctx)
    (environment : oracles.Interpretation) (store : Store ctx) :
    MaskPair.operator node.physical node.sameWires node.left node.right node.apart
      node.first node.second environment store =
    AddressedCnot.wordOperator environment (node.selectedCnot store).toList := by
  rw [MaskPair.operator_eq_first, Interval.selectedCnot]
  cases MaskPair.firstPosition node.first store with
  | none =>
      cases MaskPair.firstPosition node.second store <;>
        exact UnitaryCircuit.identity_matrix environment
  | some left =>
      cases MaskPair.firstPosition node.second store with
      | none => exact UnitaryCircuit.identity_matrix environment
      | some right =>
          change MaskPair.flipOperator node.physical node.sameWires node.left node.right
            node.apart environment left right =
            1 * (node.addressedCnot left right).operator environment
          rw [one_mul]
          exact equalWires_cnotAt_matrix node.physical.toQuantum ctx.quantumLayout node.sameWires
            oracles (node.left left).wire (node.right right).wire (node.apart left right)
            rfl rfl environment

/-- Chronological selected physical gates, in the same actual interval order. -/
private def Tree.selectedWord : {ctx : RuntimeCtx .quantum} → Tree ctx → Store ctx →
    List (AddressedCnot ctx.quantumLayout)
  | _, .empty _, _ => []
  | _, .interval node, store => (node.selectedCnot store).toList
  | _, @Tree.pair left right separate first second, store =>
      let front := ContextEmbedding.alongUnion left right separate
      let back := ContextEmbedding.alongUnionRight left right separate
      (first.selectedWord (front.store store).1).map (AddressedCnot.placed front) ++
        (second.selectedWord (back.store store).1).map (AddressedCnot.placed back)

/-- The selected physical word preserves the exact entire original register operator. -/
lemma Tree.operator_eq_selectedWord {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (environment : oracles.Interpretation) (store : Store ctx) :
    tree.operator environment store =
      AddressedCnot.wordOperator environment (tree.selectedWord store) := by
  induction tree with
  | empty ctx => exact UnitaryCircuit.identity_matrix environment
  | interval node => exact node.operator_eq_word environment store
  | @pair left right separate first second firstIH secondIH =>
      let front := ContextEmbedding.alongUnion left right separate
      let back := ContextEmbedding.alongUnionRight left right separate
      have firstPlaced (index : Fin left.systemCount) :
          (left.disjointUnion right separate).quantumLayout.wire (front.position index) =
            left.quantumLayout.wire index := front.contextEmbedding_position_wire index
      have secondPlaced (index : Fin right.systemCount) :
          (left.disjointUnion right separate).quantumLayout.wire (back.position index) =
            right.quantumLayout.wire index := back.contextEmbedding_position_wire index
      rw [Tree.operator, Tree.selectedWord, AddressedCnot.wordOperator_append,
        AddressedCnot.wordOperator_place environment front firstPlaced,
        AddressedCnot.wordOperator_place environment back secondPlaced, ← firstIH, ← secondIH]

/-- The actual placed layer reads the same interval word from its real projected Store. -/
private def layerSelectedWord (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries) (store : Store ctx) :
    List (AddressedCnot ctx.quantumLayout) :=
  let physical := placement groups unique present
  ((groupedTree groups unique present).selectedWord (physical.store store).1).map
    (AddressedCnot.placed physical)

/-- Frame placement keeps the real unitary represented by the interval CNOT word. -/
lemma layerOperator_eq_selectedWord (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries)
    (environment : oracles.Interpretation) (store : Store ctx) :
    layerOperator groups unique present environment store =
      AddressedCnot.wordOperator environment (layerSelectedWord groups unique present store) := by
  let physical := placement groups unique present
  have preserves (index : Fin (groupedCtx groups unique present).systemCount) :
      ctx.quantumLayout.wire (physical.position index) =
        (groupedCtx groups unique present).quantumLayout.wire index :=
    physical.contextEmbedding_position_wire index
  change physical.liftUnitary
      ((groupedTree groups unique present).operator environment (physical.store store).1) =
    AddressedCnot.wordOperator environment
      (((groupedTree groups unique present).selectedWord (physical.store store).1).map
        (AddressedCnot.placed physical))
  rw [Tree.operator_eq_selectedWord]
  exact (AddressedCnot.wordOperator_place environment physical preserves _).symm

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
