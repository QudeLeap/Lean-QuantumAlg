/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Leaf
public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Slices
import all QuantumAlg.Components.Gates.ClassicalMask.Leaf
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Slices
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-!
# Actual binary outcome cells paired with their original target wires

The supplied destinations keep their complete storage entries, including their
original role. A retained result remains retained. Each leaf pairs that actual
cell with its specified original physical target. No outcome value is read to
construct the fixed circuit, and no copied or replacement cell is allocated.
-/

namespace QuantumAlg.Gate.ClassicalMask

private lemma outcome_key_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (output : Fin width → CWriteRef ctx (.finite 2))
    (index : Fin width) :
    (output index).key ∈ ctx.keys :=
  List.mem_map_of_mem (output index).toCStorageRef.present

/-- Pair a real outcome's original storage entry with its specified original qubit. -/
public def outcomeLeaf {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (index : Fin width) : Leaf where
  inputKey := (output index).key
  wireKey := OwnedTarget.sliceKey ctx (target.layout.wire (target.position index))
  wire := target.layout.wire (target.position index)
  qubit := target.qubit index
  form := .outcome
  inputRole := (output index).role
  separate := fun same =>
    OwnedTarget.ownedTarget_sliceKey_ne_old ctx _ _ (outcome_key_present output index) same.symm

/-- The actual family of target/output pairs, in the original complete logical order. -/
public def outcomeLeaves {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2)) : List Leaf :=
  List.ofFn (outcomeLeaf target output)

/-- The real output role is retained exactly, with no workspace assumption. -/
public lemma outcomeLeaf_inputRole {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (index : Fin width) :
    (outcomeLeaf target output index).inputRole = (output index).role := by rfl

/-- No additional leaf appears for the retained spectator bank. -/
public lemma outcomeLeaves_length {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2)) :
    (outcomeLeaves target output).length = width := by
  simp only [outcomeLeaves, List.length_ofFn]

/-- Distinct logical positions retain distinct actual singleton grouping keys. -/
public lemma outcomeLeaves_wire_key_injective {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2)) :
    Function.Injective (fun index => (outcomeLeaf target output index).wireKey) := by
  intro first second same
  apply target.position.injective
  apply target.layout.identityInjective
  have numeric := congrArg StorageKey.id same
  exact Nat.add_left_cancel numeric

/-- No actual classical destination aliases any singleton quantum grouping key. -/
public lemma outcomeLeaves_keys_separate {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (first second : Fin width) :
    (outcomeLeaf target output first).inputKey ≠ (outcomeLeaf target output second).wireKey := by
  intro same
  exact OwnedTarget.ownedTarget_sliceKey_ne_old ctx _ _
    (outcome_key_present output first) same.symm

/-- Each complete selected entry occurs in the existing strict view with its original role. -/
public lemma outcomeLeaf_entries_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (index : Fin width) :
    (outcomeLeaf target output index).entries ⊆ target.slicedContext.entries := by
  intro entry present
  change entry ∈ [.storage (output index).key (output index).role (.finite 2),
    (OwnedTarget.wireSlice ctx (target.layout.wire (target.position index))).entry] at present
  rcases List.mem_cons.mp present with rfl | rest
  · exact (target.sliceView.storage_mem_iff _ (output index).role (.finite 2)).mp
      (output index).toCStorageRef.present
  · have same := List.mem_singleton.mp rest
    subst entry
    have wirePresent : target.layout.wire (target.position index) ∈ target.layout.wires :=
      List.mem_ofFn.mpr ⟨target.position index, rfl⟩
    have slicePresent :
        OwnedTarget.wireSlice ctx (target.layout.wire (target.position index)) ∈
          target.slices := List.mem_map_of_mem wirePresent
    change _ ∈ target.before ++ target.slices.map OwnedLayoutSlice.entry ++ target.after
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem slicePresent))

/-- The whole selected family consists only of complete actual viewed entries. -/
public lemma outcomeLeaves_entries_present {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2)) :
    (outcomeLeaves target output).flatMap Leaf.entries ⊆ target.slicedContext.entries := by
  intro entry present
  obtain ⟨leaf, inLeaves, inLeaf⟩ := List.mem_flatMap.mp present
  obtain ⟨index, same⟩ := List.mem_ofFn.mp inLeaves
  subst leaf
  exact outcomeLeaf_entries_present target output index inLeaf

end QuantumAlg.Gate.ClassicalMask
