/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
public import QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView

/-!
# Strict one-wire slices of the original complete owned bank

Every original bank wire receives a fresh grouping key, in its original order.
The complete before/after entry lists remain literal spectators. The existing
OwnedLayoutView constructor certifies the actual scoped change; no role-erasing
view or new execution instruction is used. Empty banks produce empty slices.
-/

namespace QuantumAlg.Gate.ClassicalMask.OwnedTarget

/-- A fresh grouping key depends only on the actual context and physical identity. -/
public def sliceKey (ctx : RuntimeCtx .quantum) (wire : QuantumWire) : StorageKey :=
  ⟨ctx.canonicalFreshKey.id + wire.identity⟩

/-- One original owned wire, with its dimension and identity unchanged. -/
public def wireSlice (ctx : RuntimeCtx .quantum) (wire : QuantumWire) : OwnedLayoutSlice where
  key := sliceKey ctx wire
  count := 1
  layout := QuantumLayout.ofWires [wire] (by simp)

/-- Every bank wire is sliced, including unselected spectator systems. -/
public def slices {ctx : RuntimeCtx .quantum} {width : Nat} (target : OwnedTarget ctx width) :
    List OwnedLayoutSlice :=
  target.layout.wires.map (wireSlice ctx)

/-- No new quantum grouping key aliases any existing classical or quantum entry key. -/
public lemma ownedTarget_sliceKey_ne_old (ctx : RuntimeCtx .quantum) (wire : QuantumWire)
    (key : StorageKey) (present : key ∈ ctx.keys) : sliceKey ctx wire ≠ key := by
  intro same
  have bounded : key.id ≤ (ctx.keys.map StorageKey.id).foldr Nat.max 0 :=
    List.le_max_of_le' 0 (List.mem_map_of_mem present) le_rfl
  have equal := congrArg StorageKey.id same
  simp only [sliceKey, RuntimeCtx.canonicalFreshKey] at equal
  omega

/-- Slicing retains the full original ordered bank, including the zero-wire case. -/
public lemma ownedTarget_slices_wires {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) :
    ((slices target).flatMap fun slice => slice.layout.wires) = target.layout.wires := by
  simp only [slices, List.flatMap_map, wireSlice, QuantumLayout.wires_ofWires]
  exact List.flatMap_singleton' target.layout.wires

private lemma sliceKeys_nodup {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) :
    ((slices target).map (fun slice => slice.key)).Nodup := by
  have original : (target.layout.wires.map QuantumWire.identity).Nodup := by
    simpa only [QuantumLayout.wires, QuantumLayout.identities, List.map_ofFn,
      Function.comp_def] using
      target.layout.identities_nodup
  have injective : Function.Injective
      (fun identity : Nat => (⟨ctx.canonicalFreshKey.id + identity⟩ : StorageKey)) := by
    intro first second same
    exact Nat.add_left_cancel (congrArg StorageKey.id same)
  simpa only [slices, List.map_map, Function.comp_def, wireSlice, sliceKey] using
    original.map injective

private lemma oldKey_not_mem_slices {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (key : StorageKey) (present : key ∈ ctx.keys) :
    key ∉ (slices target).map (fun slice => slice.key) := by
  simp only [slices, List.map_map, Function.comp_def, wireSlice, List.mem_map]
  rintro ⟨wire, _, equal⟩
  exact ownedTarget_sliceKey_ne_old ctx wire key present equal

private lemma slicedEntries_keys_nodup {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) :
    ((target.before ++ (slices target).map OwnedLayoutSlice.entry ++ target.after).map
      RuntimeEntry.key).Nodup := by
  have original := ctx.keysNodup
  rw [target.entries, List.map_append, List.map_cons] at original
  change (target.before.map RuntimeEntry.key ++
    target.key :: target.after.map RuntimeEntry.key).Nodup at original
  have parts := List.nodup_append'.mp original
  have last := List.nodup_cons.mp parts.2.1
  have beforePresent (key : StorageKey) (present : key ∈ target.before.map RuntimeEntry.key) :
      key ∈ ctx.keys := by
    change key ∈ ctx.entries.map RuntimeEntry.key
    rw [target.entries, List.map_append]
    exact List.mem_append_left _ present
  have afterPresent (key : StorageKey) (present : key ∈ target.after.map RuntimeEntry.key) :
      key ∈ ctx.keys := by
    change key ∈ ctx.entries.map RuntimeEntry.key
    rw [target.entries, List.map_append, List.map_cons]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ present)
  simp only [List.map_append, List.map_map, Function.comp_def, OwnedLayoutSlice.entry,
    RuntimeEntry.key, List.append_assoc]
  apply parts.1.append
    ((sliceKeys_nodup target).append last.2 (List.disjoint_left.mpr ?_))
    (List.disjoint_left.mpr ?_)
  · intro key inSlices inAfter
    exact oldKey_not_mem_slices target key (afterPresent key inAfter) inSlices
  · intro key inBefore inRest
    rcases List.mem_append.mp inRest with inSlices | inAfter
    · exact oldKey_not_mem_slices target key (beforePresent key inBefore) inSlices
    · exact (List.disjoint_left.mp parts.2.2) inBefore
        (List.mem_cons_of_mem target.key inAfter)

/-- The actual inner context keeps every old nonbank entry and every original bank wire. -/
public def slicedContext {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) : RuntimeCtx .quantum :=
  OwnedLayoutView.scopedContext ctx target.before target.after target.key target.layout
    target.entries (slices target) (ownedTarget_slices_wires target)
    (slicedEntries_keys_nodup target)

/-- The existing strict scope certificate changes only this original owned bank's grouping. -/
public def sliceView {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) : OwnedLayoutView ctx (slicedContext target) :=
  OwnedLayoutView.ofSlices ctx target.before target.after target.key target.layout
    target.entries (slices target) (ownedTarget_slices_wires target)
    (slicedEntries_keys_nodup target)

end QuantumAlg.Gate.ClassicalMask.OwnedTarget
