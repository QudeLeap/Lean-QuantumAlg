/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Core.Base.Accounting.Context
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Nodup

/-!
# The complete frame remaining after actual mask entries are selected

Removal uses exact storage-entry identity. The context's unique keys certify
that a selected key refers to the same complete entry, including its shape,
ownership role and physical layout. No quantum-wire count decides membership.
The retained list is an actual sublist, so every unselected entry and physical
spectator remains present. The empty selection retains the whole context.
-/

namespace QuantumAlg.Gate.ClassicalMask

/-- Retain exactly those actual entries whose keys are not selected. -/
public def maskFrameEntries (viewed : RuntimeCtx .quantum)
    (selected : List (RuntimeEntry .quantum)) : List (RuntimeEntry .quantum) :=
  viewed.entries.filter fun entry => decide (entry.key ∉ selected.map RuntimeEntry.key)

private lemma maskFrame_sublist (viewed : RuntimeCtx .quantum)
    (selected : List (RuntimeEntry .quantum)) :
    List.Sublist (maskFrameEntries viewed selected) viewed.entries :=
  List.filter_sublist

/-- The frame is an actual context on exactly the unselected entries. -/
public def maskFrame (viewed : RuntimeCtx .quantum)
    (selected : List (RuntimeEntry .quantum)) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (maskFrameEntries viewed selected)
    (List.Nodup.sublist ((maskFrame_sublist viewed selected).map RuntimeEntry.key)
      viewed.keysNodup)
    (List.Nodup.sublist
      (((maskFrame_sublist viewed selected).flatMap RuntimeEntry.quantumWires).map
        QuantumWire.identity) viewed.identitiesNodup)

/-- Empty width retains the complete actual context as its spectator branch. -/
public lemma maskFrame_empty_entries (viewed : RuntimeCtx .quantum) :
    (maskFrame viewed []).entries = viewed.entries := by
  simp [maskFrame, maskFrameEntries, RuntimeCtx.ofEntries]

/-- Actual membership and distinct selected keys determine the complete entry permutation. -/
public lemma maskFrame_complete_entries (viewed : RuntimeCtx .quantum)
    (selected : List (RuntimeEntry .quantum))
    (selectedKeys : (selected.map RuntimeEntry.key).Nodup)
    (present : selected ⊆ viewed.entries) :
    (selected ++ (maskFrame viewed selected).entries).Perm viewed.entries := by
  have selectedNodup : selected.Nodup := List.Nodup.of_map RuntimeEntry.key selectedKeys
  have frameNodup : (maskFrameEntries viewed selected).Nodup :=
    List.Nodup.of_map RuntimeEntry.key (maskFrame viewed selected).keysNodup
  have separate : List.Disjoint selected (maskFrameEntries viewed selected) := by
    apply List.disjoint_left.mpr
    intro entry inSelected inFrame
    have absent : entry.key ∉ selected.map RuntimeEntry.key := by
      simpa only [maskFrameEntries, List.mem_filter, decide_eq_true_eq] using
        (List.mem_filter.mp inFrame).2
    exact absent (List.mem_map_of_mem inSelected)
  apply (List.perm_ext_iff_of_nodup
    (selectedNodup.append frameNodup separate)
    (List.Nodup.of_map RuntimeEntry.key viewed.keysNodup)).mpr
  intro entry
  rw [List.mem_append]
  constructor
  · rintro (inSelected | inFrame)
    · exact present inSelected
    · exact (List.mem_filter.mp inFrame).1
  · intro inViewed
    by_cases chosen : entry.key ∈ selected.map RuntimeEntry.key
    · obtain ⟨chosenEntry, inSelected, sameKey⟩ := List.mem_map.mp chosen
      have sameEntry : chosenEntry = entry :=
        List.inj_on_of_nodup_map viewed.keysNodup (present inSelected) inViewed sameKey
      exact Or.inl (sameEntry ▸ inSelected)
    · exact Or.inr (List.mem_filter.mpr ⟨inViewed, by simpa using chosen⟩)

end QuantumAlg.Gate.ClassicalMask
