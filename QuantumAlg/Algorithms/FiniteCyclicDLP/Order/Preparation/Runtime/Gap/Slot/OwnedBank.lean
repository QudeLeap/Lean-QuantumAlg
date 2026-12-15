/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Slices
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Core.Execution.Context.Embedding.Selection

/-! # Construct the actual open-rotation placement by slicing the original owned bank -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Gate.ClassicalMask Execution

noncomputable section

private lemma selected_disjoint {left right whole : RuntimeCtx .quantum}
    (cover : (left.entries ++ right.entries).Perm whole.entries) :
    left.StorageDisjoint right := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint left right).mpr
  have keys := (cover.map RuntimeEntry.key).nodup_iff.mpr whole.keysNodup
  have wires := ((cover.flatMap_right RuntimeEntry.quantumWires).map QuantumWire.identity
    ).nodup_iff.mpr whole.identitiesNodup
  rw [List.map_append] at keys
  rw [List.flatMap_append, List.map_append] at wires
  exact ⟨(List.nodup_append'.mp keys).2.2, (List.nodup_append'.mp wires).2.2⟩

private def keepFrame (selected scope : RuntimeCtx .quantum)
    (present : selected.entries ⊆ scope.entries) : ContextEmbedding selected scope where
  keys := Function.Embedding.refl _
  physical := Function.Embedding.refl _
  frame := maskFrame scope selected.entries
  separate := by
    rw [runtimeCtx_relabel_refl]
    exact selected_disjoint (maskFrame_complete_entries scope selected.entries selected.keysNodup
      present)
  covers := by
    change ((selected.relabel _ _).entries ++ (maskFrame scope selected.entries).entries).Perm
      scope.entries
    rw [runtimeCtx_relabel_refl]
    exact maskFrame_complete_entries scope selected.entries selected.keysNodup present

variable {ctx : RuntimeCtx .quantum} {degree width : Nat} (bank : OwnedTarget ctx degree)
    (control target : Fin degree) (different : control ≠ target)
    (one : CStorageRef ctx (.unsignedWord 1)) (divisor : CStorageRef ctx (.unsignedWord width))
    (separatedWords : one.key ≠ divisor.key)

private def wireEntry (index : Fin degree) : RuntimeEntry .quantum :=
  (OwnedTarget.wireSlice ctx (bank.layout.wire (bank.position index))).entry

private def wordEntry {bits : Nat} (reference : CStorageRef ctx (.unsignedWord bits)) :
    RuntimeEntry .quantum :=
  .storage reference.key reference.role (.unsignedWord bits)

private lemma wirePresent (index : Fin degree) :
    wireEntry bank index ∈ bank.slicedContext.entries := by
  have inLayout : bank.layout.wire (bank.position index) ∈ bank.layout.wires :=
    List.mem_ofFn.mpr ⟨bank.position index, rfl⟩
  have inBank : OwnedTarget.wireSlice ctx (bank.layout.wire (bank.position index)) ∈
      bank.slices := List.mem_map_of_mem inLayout
  change _ ∈ bank.before ++ bank.slices.map OwnedLayoutSlice.entry ++ bank.after
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem inBank))

private lemma sliceKey_off_word {bits : Nat} (index : Fin degree)
    (input : CStorageRef ctx (.unsignedWord bits)) :
    (wireEntry bank index).key ≠ input.key :=
  OwnedTarget.ownedTarget_sliceKey_ne_old ctx _ input.key
    (List.mem_map_of_mem input.present)

include different in
private lemma differentWire :
    (wireEntry bank control).key ≠ (wireEntry bank target).key := by
  intro same
  apply different
  apply bank.position.injective
  apply bank.layout.identityInjective
  have value := congrArg StorageKey.id same
  change ctx.canonicalFreshKey.id + (bank.layout.wire (bank.position control)).identity =
    ctx.canonicalFreshKey.id + (bank.layout.wire (bank.position target)).identity at value
  exact Nat.add_left_cancel value

private def controlChild : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries [wireEntry bank control] (by simp)
    (by simp [wireEntry, OwnedTarget.wireSlice, OwnedLayoutSlice.entry,
      RuntimeEntry.quantumWires, QuantumLayout.wires_ofWires])

private def targetChild (differentWords : one.key ≠ divisor.key) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries [wordEntry one, wordEntry divisor, wireEntry bank target] (by
    have first := (sliceKey_off_word bank target one).symm
    have second := (sliceKey_off_word bank target divisor).symm
    change [one.key, divisor.key, (wireEntry bank target).key].Nodup
    simp [differentWords, first, second])
    (by simp [wordEntry, wireEntry, OwnedTarget.wireSlice, OwnedLayoutSlice.entry,
      RuntimeEntry.quantumWires, QuantumLayout.wires_ofWires])

include different in
private lemma childDisjoint :
    (controlChild bank control).StorageDisjoint (targetChild bank target one divisor
      separatedWords) := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  constructor
  · have first := sliceKey_off_word bank control one
    have second := sliceKey_off_word bank control divisor
    have wires := differentWire bank control target different
    change [(wireEntry bank control).key].Disjoint
      [one.key, divisor.key, (wireEntry bank target).key]
    simp [first, second, wires]
  · have distinct : (bank.layout.wire (bank.position control)).identity ≠
        (bank.layout.wire (bank.position target)).identity :=
      fun same => different (bank.position.injective (bank.layout.identityInjective same))
    change [(bank.layout.wire (bank.position control)).identity].Disjoint
      [(bank.layout.wire (bank.position target)).identity]
    apply List.disjoint_left.mpr
    intro key atControl atTarget
    exact distinct ((List.mem_singleton.mp atControl).symm.trans
      (List.mem_singleton.mp atTarget))

private def controlSpot : Fin (controlChild bank control).systemCount :=
  ⟨0, by change 0 < 1; decide⟩

private def targetSpot : Fin (targetChild bank target one divisor separatedWords).systemCount :=
  ⟨0, by change 0 < 1; decide⟩

/-- The real controlled rotation is placed inside the complete original owned bank. -/
def OpenRotationPlacement.onOwnedBank :
    OpenRotationPlacement (bank.contextPosition control) (bank.contextPosition target)
      (.storage one) (.storage divisor) := by
  let left := controlChild bank control
  let right := targetChild bank target one divisor separatedWords
  let apart := childDisjoint bank control target different one divisor separatedWords
  let pair := left.disjointUnion right apart
  let view := bank.sliceView
  have available : pair.entries ⊆ bank.slicedContext.entries := by
    intro entry present
    change entry ∈ [wireEntry bank control, wordEntry one, wordEntry divisor, wireEntry bank target]
      at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact wirePresent bank control
    · exact (view.storage one).present
    · exact (view.storage divisor).present
    · exact wirePresent bank target
  let placement := keepFrame pair bank.slicedContext available
  let localOne : CStorageRef right (.unsignedWord 1) := ⟨one.key, one.role, .here⟩
  let localDivisor : CStorageRef right (.unsignedWord width) := ⟨divisor.key, divisor.role,
    .there .here⟩
  let leftSpot := controlSpot bank control
  let rightSpot := targetSpot bank target one divisor separatedWords
  have leftWire : left.quantumLayout.wire leftSpot = bank.layout.wire (bank.position control) :=
    rfl
  have rightWire : right.quantumLayout.wire rightSpot = bank.layout.wire (bank.position target) :=
    rfl
  have keeps_input {shape : CShape} (orig : CStorageRef ctx shape)
      (localRef : CStorageRef right shape) (same : localRef.key = orig.key)
      (store : Store ctx) :
      (view.store store).read
          (placement.input (ContextUnion.inputRight apart (.storage localRef))) =
        store.read (.storage orig) := by
    have equivalent : placement.input (ContextUnion.inputRight apart (.storage localRef)) =
        .storage (view.storage orig) := by
      change CInputRef.storage _ = CInputRef.storage _
      apply congrArg CInputRef.storage
      exact CStorageRef.storageRef_eq_of_key _ _ same
    rw [equivalent, view.store_read]
  refine ⟨bank.slicedContext, view, left, right, apart, placement, leftSpot, rightSpot,
    (congrArg QuantumWire.dimension leftWire).trans (bank.qubit control),
    (congrArg QuantumWire.dimension rightWire).trans (bank.qubit target),
    ?_, ?_, .storage localOne, .storage localDivisor,
    keeps_input one localOne rfl, keeps_input divisor localDivisor rfl⟩
  · symm
    apply bank.ownedTarget_contextPosition_unique control
    rw [view.sourcePosition_wire, placement.contextEmbedding_position_wire,
      ContextUnion.contextUnion_left_wire, leftWire]
    rfl
  · symm
    apply bank.ownedTarget_contextPosition_unique target
    rw [view.sourcePosition_wire, placement.contextEmbedding_position_wire,
      ContextUnion.contextUnion_right_wire, rightWire]
    rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
