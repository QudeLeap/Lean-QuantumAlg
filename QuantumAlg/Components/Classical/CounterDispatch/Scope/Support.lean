/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Selected
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Store
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Complete Store support at the actual selected child boundary

The actual tag entry, paid Size scope, counter entries and native initialization
preserve every supported property of the child Store. The same property survives
each real comparison and increment. These are support lemmas for the existing
execution; no alternative Circuit, record or selected-execution function is defined.

In particular, the property may witness an original positive input block and
its complete prepared Store. It is used at the quantum arm's input, not asserted
of the arm's possibly changed output. All actual records, prior History, hidden
state, arbitrary Reference and subnormalized mass remain in the execution.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma pushed_store_supported {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (key : StorageKey) (added : CShape) (fresh : key ∉ ctx.keys)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History) (property : Store ctx → Prop)
    (all : ∀ entry, 0 < (state.block entry).mass → property entry.1)
    (result : Store (ctx.addWorkspace key added fresh) × History)
    (positive : 0 < ((state.pushWorkspace key added fresh).block result).mass) :
    property (Store.popWorkspace key added fresh result.1) := by
  rw [State.state_pushWorkspace_as_mapClassical] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry => (entry.1.pushWorkspace key added fresh, entry.2)) result).mp positive
  have stored : original.1.pushWorkspace key added fresh = result.1 := congrArg Prod.fst same
  rw [← stored, Store.popWorkspace_pushWorkspace]
  exact all original supported

private lemma counterState_local_supported
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (capacity : Nat) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History)) (property : Store ctx → Prop)
    (all : ∀ entry, 0 < (state.block entry).mass →
      property (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh entry.1))
    (result : Store (Frame.context ctx (controlWidth capacity)) × (model.HiddenState × History))
    (positive : 0 < ((counterState capacity Reference state).block result).mass) :
    property (((Frame.placement ctx (controlWidth capacity)).store result.1).1) := by
  let width := controlWidth capacity
  have actual : property
      (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh
        (Store.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
          (Frame.tagCtx ctx width).canonicalFreshKey_fresh
          (Store.popWorkspace (Frame.testKey ctx width) .bit
            (Frame.counterCtx ctx width).canonicalFreshKey_fresh result.1))) := by
    apply pushed_store_supported (Frame.testKey ctx width) .bit
      (Frame.counterCtx ctx width).canonicalFreshKey_fresh Reference
      (state.pushWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
        (Frame.tagCtx ctx width).canonicalFreshKey_fresh)
      (fun store => property
        (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord width)
          ctx.canonicalFreshKey_fresh
          (Store.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
            (Frame.tagCtx ctx width).canonicalFreshKey_fresh store))) ?_ result positive
    intro middle supported
    exact pushed_store_supported (Frame.counterKey ctx width) (.unsignedWord width)
      (Frame.tagCtx ctx width).canonicalFreshKey_fresh Reference state
      (fun store => property (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord width)
        ctx.canonicalFreshKey_fresh store)) all middle supported
  simpa only [Frame.placement_store_eq_popWorkspaces] using actual

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

private lemma size_local_store (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (store : Store (Frame.tagCtx ctx (controlWidth capacity))) :
    Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
      ctx.canonicalFreshKey_fresh
      (BitWidth.Size.Scope.record (model := model) capacity (inputInTag capacity input)
        (tagInTag (ctx := ctx) capacity) store).1 =
      Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh store := by
  apply Store.store_eq_of_storage_reads
  intro shape observed
  rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace]
  apply BitWidth.Size.Scope.record_other
  change Frame.tagKey ctx ∉ _
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => ctx.canonicalFreshKey_fresh
    (CInputRef.storageKeys_subset_context (.storage observed) present)

private lemma size_local_supported (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History))
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass →
      property (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh entry.1)) :
    ∀ result, 0 < (((BitWidth.Size.Scope.code capacity (inputInTag capacity input)
      (tagInTag (ctx := ctx) capacity)).execute environment Reference state).block result).mass →
      property (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh result.1) := by
  intro result positive
  rw [BitWidth.Size.Scope.code_record_execute] at positive
  obtain ⟨original, same, positiveOriginal⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let actual := BitWidth.Size.Scope.record (model := model) capacity
          (inputInTag capacity input) (tagInTag (ctx := ctx) capacity) entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) result).mp positive
  have stored : (BitWidth.Size.Scope.record (model := model) capacity
      (inputInTag capacity input) (tagInTag (ctx := ctx) capacity) original.1).1 = result.1 :=
    congrArg Prod.fst same
  rw [← stored, size_local_store]
  exact supported original positiveOriginal

private lemma initialized_local_store (width : Nat) (store : Store (Frame.context ctx width)) :
    ((Frame.placement ctx width).store
      (CounterDispatch.initializationStep (model := model)
        (Frame.counterRef ctx width) (Frame.testRef ctx width) store).1).1 =
      ((Frame.placement ctx width).store store).1 := by
  apply Store.store_eq_of_storage_reads
  intro shape observed
  rw [Frame.placement_store_read, Frame.placement_store_read]
  exact initialized_read_other (Frame.counterRef ctx width) (Frame.testRef ctx width)
    (Frame.liftInput width (.storage observed))
    (Frame.liftInput_counterAvoids width (.storage observed))
    (Frame.liftInput_testAvoids width (.storage observed)) store

private lemma initialized_local_supported (width : Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx width) Reference (model.HiddenState × History))
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass →
      property (((Frame.placement ctx width).store entry.1).1)) :
    ∀ result, 0 < (((initialization (model := model)
      (Frame.counterRef ctx width) (Frame.testRef ctx width)).execute
        environment Reference state).block result).mass →
      property (((Frame.placement ctx width).store result.1).1) := by
  intro result positive
  rw [initialization_execute] at positive
  obtain ⟨original, same, positiveOriginal⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let actual := initializationStep (model := model)
          (Frame.counterRef ctx width) (Frame.testRef ctx width) entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) result).mp positive
  have stored : (initializationStep (model := model)
      (Frame.counterRef ctx width) (Frame.testRef ctx width) original.1).1 = result.1 :=
    congrArg Prod.fst same
  rw [← stored, initialized_local_store]
  exact supported original positiveOriginal

/-- The actual paid prefix preserves every supported property of the complete child Store.
The statement stops before the selected quantum arm; it imposes no property on that arm's output. -/
lemma prefix_local_supported (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass → property entry.1) :
    let width := controlWidth capacity
    let tagged := state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width)
      ctx.canonicalFreshKey_fresh
    let sized := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
      (tagInTag (ctx := ctx) capacity)).execute environment Reference tagged
    let opened := counterState capacity Reference sized
    ∀ result, 0 < (((initialization (model := model)
      (Frame.counterRef ctx width) (Frame.testRef ctx width)).execute
        environment Reference opened).block result).mass →
      property (((Frame.placement ctx width).store result.1).1) := by
  let width := controlWidth capacity
  let tagged := state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let sized := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity)).execute environment Reference tagged
  have tagSupported := pushed_store_supported (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh Reference state property supported
  have sizeSupported := size_local_supported capacity input environment Reference
    tagged property tagSupported
  have openedSupported := counterState_local_supported capacity Reference sized
    property sizeSupported
  exact initialized_local_supported width environment Reference
    (counterState capacity Reference sized) property openedSupported

/-- Each real comparison preserves the same incoming child-Store support at the arm boundary. -/
lemma compared_local_supported (width : Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx width) Reference (model.HiddenState × History))
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass →
      property (((Frame.placement ctx width).store entry.1).1)) :
    ∀ result, 0 < (((Native.leaf (model := model) (allowAllocation := false)
      (compareOp (readWord (Frame.tagRef ctx width)) (Frame.counterRef ctx width)
        (Frame.testRef ctx width))).execute environment Reference state).block result).mass →
      property (((Frame.placement ctx width).store result.1).1) := by
  intro result positive
  apply native_supported (compareOp (readWord (Frame.tagRef ctx width))
    (Frame.counterRef ctx width) (Frame.testRef ctx width)) environment Reference state
    (fun store => property (((Frame.placement ctx width).store store).1)) ?_ result positive
  intro entry supportedEntry
  have preserved : ((Frame.placement ctx width).store
      (entry.1.applyOp (compareOp (readWord (Frame.tagRef ctx width))
        (Frame.counterRef ctx width) (Frame.testRef ctx width)))).1 =
      ((Frame.placement ctx width).store entry.1).1 := by
    apply Store.store_eq_of_storage_reads
    intro shape observed
    rw [Frame.placement_store_read, Frame.placement_store_read]
    exact Store.read_applyOp_of_not_mem_storageKeys entry.1 _
      (Frame.liftInput width (.storage observed))
      (Frame.liftInput_testAvoids width (.storage observed))
  rw [preserved]
  exact supported entry supportedEntry

/-- Each real counter increment preserves the complete pre-arm child-Store support. -/
lemma incremented_local_supported (width : Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx width) Reference (model.HiddenState × History))
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass →
      property (((Frame.placement ctx width).store entry.1).1)) :
    ∀ result, 0 < (((Native.leaf (model := model) (allowAllocation := false)
      (incrementOp (Frame.counterRef ctx width))).execute
        environment Reference state).block result).mass →
      property (((Frame.placement ctx width).store result.1).1) := by
  intro result positive
  apply native_supported (incrementOp (Frame.counterRef ctx width))
    environment Reference state
    (fun store => property (((Frame.placement ctx width).store store).1)) ?_ result positive
  intro entry supportedEntry
  have preserved : ((Frame.placement ctx width).store
      (entry.1.applyOp (incrementOp (Frame.counterRef ctx width)))).1 =
      ((Frame.placement ctx width).store entry.1).1 := by
    apply Store.store_eq_of_storage_reads
    intro shape observed
    rw [Frame.placement_store_read, Frame.placement_store_read]
    exact Store.read_applyOp_of_not_mem_storageKeys entry.1 _
      (Frame.liftInput width (.storage observed))
      (Frame.liftInput_counterAvoids width (.storage observed))
  rw [preserved]
  exact supported entry supportedEntry

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
