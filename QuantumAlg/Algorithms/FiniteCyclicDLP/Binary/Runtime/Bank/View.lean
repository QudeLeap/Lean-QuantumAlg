/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Layout
import all QuantumAlg.Core.Base.Accounting.Context.Bank

/-! # Keep the same owned bank while exposing both phase slices inside one lexical scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

noncomputable section

variable (geometry : Geometry) (ctx : RuntimeCtx .quantum)

/-- The original bank viewed as its two phase slices and its group spectator. -/
structure ExponentView (geometry : Geometry) (ctx : RuntimeCtx .quantum) where
  viewed : RuntimeCtx .quantum
  view : OwnedLayoutView ctx viewed
  first : OwnedBank viewed
  second : OwnedBank viewed
  firstWidth : first.count = geometry.phaseWidth
  secondWidth : second.count = geometry.phaseWidth

private def groupSliceKey : StorageKey :=
  (ctx.addWorkspace ctx.canonicalFreshKey .unit ctx.canonicalFreshKey_fresh).canonicalFreshKey

private lemma groupSliceKey_fresh :
    groupSliceKey ctx ∉ ctx.canonicalFreshKey :: ctx.keys := by
  exact RuntimeCtx.runtimeCtx_canonicalFreshKey_fresh
    (ctx.addWorkspace ctx.canonicalFreshKey .unit ctx.canonicalFreshKey_fresh)

private def phaseSlices (bankKey : StorageKey) : List OwnedLayoutSlice :=
  [⟨bankKey, geometry.phaseWidth, firstLayout geometry⟩,
    ⟨ctx.canonicalFreshKey, geometry.phaseWidth, secondLayout geometry⟩,
    ⟨groupSliceKey ctx, geometry.orderWidth, geometry.workspaceLayout⟩]

private lemma phaseSlices_wires (bankKey : StorageKey) :
    ((phaseSlices geometry ctx bankKey).flatMap fun slice => slice.layout.wires) =
      geometry.layout.wires := by
  exact bankSlices_wires geometry

private lemma phaseSlices_keys (before after : List (RuntimeEntry .quantum)) (bankKey : StorageKey)
    (owned : ctx.entries = before ++ .ownedLayout bankKey geometry.layout :: after) :
    ((before ++ (phaseSlices geometry ctx bankKey).map OwnedLayoutSlice.entry ++ after).map
      RuntimeEntry.key).Nodup := by
  let beforeKeys := before.map RuntimeEntry.key
  let afterKeys := after.map RuntimeEntry.key
  let secondKey := ctx.canonicalFreshKey
  let groupKey := groupSliceKey ctx
  have original : ctx.keys = beforeKeys ++ bankKey :: afterKeys := by
    change ctx.entries.map RuntimeEntry.key = _
    rw [owned, List.map_append]
    rfl
  have extra : ([groupKey, secondKey] ++ ctx.keys).Nodup := by
    exact List.nodup_cons.mpr ⟨groupSliceKey_fresh ctx,
      List.nodup_cons.mpr ⟨ctx.canonicalFreshKey_fresh, ctx.keysNodup⟩⟩
  have reordered : ((beforeKeys ++ [bankKey, secondKey, groupKey]) ++ afterKeys).Perm
      ([groupKey, secondKey] ++ ctx.keys) := by
    rw [original]
    have moved : (((beforeKeys ++ [bankKey]) ++ [secondKey, groupKey]) ++ afterKeys).Perm
        (([secondKey, groupKey] ++ (beforeKeys ++ [bankKey])) ++ afterKeys) :=
      (List.perm_append_comm).append_right afterKeys
    have swapped : ([secondKey, groupKey] ++ ctx.keys).Perm
        ([groupKey, secondKey] ++ ctx.keys) :=
      (List.Perm.swap groupKey secondKey []).append_right ctx.keys
    rw [original] at swapped
    have rotated : ((beforeKeys ++ [bankKey, secondKey, groupKey]) ++ afterKeys).Perm
        ([secondKey, groupKey] ++ (beforeKeys ++ bankKey :: afterKeys)) := by
      simpa only [List.append_assoc, List.singleton_append] using moved
    exact rotated.trans swapped
  rw [List.map_append, List.map_append]
  change ((beforeKeys ++ [bankKey, secondKey, groupKey]) ++ afterKeys).Nodup
  exact reordered.nodup_iff.mpr extra

/-- Select both original slices inside an actual caller that already owns the complete bank. -/
def openExponentView (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : ctx.entries = before ++ .ownedLayout key geometry.layout :: after) :
    ExponentView geometry ctx :=
  let slices := phaseSlices geometry ctx key
  let view := OwnedLayoutView.ofSlices ctx before after key geometry.layout owned slices
    (phaseSlices_wires geometry ctx key) (phaseSlices_keys geometry ctx before after key owned)
  let group := RuntimeEntry.ownedLayout (groupSliceKey ctx) geometry.workspaceLayout
  let left := RuntimeEntry.ownedLayout key (firstLayout geometry)
  let right := RuntimeEntry.ownedLayout ctx.canonicalFreshKey (secondLayout geometry)
  ⟨_, view,
    ⟨before, right :: group :: after, key, geometry.phaseWidth, firstLayout geometry,
      by
        change before ++ [left, right, group] ++ after =
          before ++ left :: right :: group :: after
        simp [List.append_assoc]⟩,
    ⟨before ++ [left], group :: after, ctx.canonicalFreshKey, geometry.phaseWidth,
      secondLayout geometry, by
        change before ++ [left, right, group] ++ after =
          (before ++ [left]) ++ right :: group :: after
        simp [List.append_assoc]⟩, rfl, rfl⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
