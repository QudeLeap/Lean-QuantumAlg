/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Store.Ext
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Components.Classical.CounterDispatch.Endpoint
import all QuantumAlg.Components.Classical.CounterDispatch.Record
import all QuantumAlg.Components.Classical.BitWidth.Size.Scope

/-!
# The actual paid selection prefix preserves the complete child Store

Size writes its real fresh tag. Counter initialization, comparison and
increment write only their real protected controls. The complete existing
selection record, including its hit or missing result and path injection,
therefore exposes exactly the original Store through the actual child frame.
This equality transports an earlier preparation witness without repeating
preparation or adding a value premise at the selected child.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

noncomputable section

open Execution

variable {kind : ProblemKind} {ctx : RuntimeCtx kind}

private def liftInput (width : Nat) {shape : CShape} (input : CInputRef ctx shape) :
    CInputRef (context ctx width) shape :=
  ((input.underWorkspace (tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).underWorkspace (counterKey ctx width) (.unsignedWord width)
      (tagCtx ctx width).canonicalFreshKey_fresh).underWorkspace (testKey ctx width) .bit
        (counterCtx ctx width).canonicalFreshKey_fresh

private lemma liftInput_storageKeys (width : Nat) {shape : CShape}
    (input : CInputRef ctx shape) :
    (liftInput width input).storageKeys = input.storageKeys := by
  simp only [liftInput, CInputRef.storageKeys_underWorkspace]

private lemma liftInput_counterAvoids (width : Nat) {shape : CShape}
    (input : CInputRef ctx shape) :
    counterKey ctx width ∉ (liftInput width input).storageKeys := by
  rw [liftInput_storageKeys]
  exact fun present => counter_fresh ctx width
    (CInputRef.storageKeys_subset_context input present)

private lemma liftInput_testAvoids (width : Nat) {shape : CShape}
    (input : CInputRef ctx shape) :
    testKey ctx width ∉ (liftInput width input).storageKeys := by
  rw [liftInput_storageKeys]
  exact fun present => test_fresh ctx width
    (CInputRef.storageKeys_subset_context input present)

private lemma placement_store_eq_popWorkspaces (width : Nat)
    (original : Store (context ctx width)) :
    ((placement ctx width).store original).1 =
      Store.popWorkspace (tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh
        (Store.popWorkspace (counterKey ctx width) (.unsignedWord width)
          (tagCtx ctx width).canonicalFreshKey_fresh
          (Store.popWorkspace (testKey ctx width) .bit
            (counterCtx ctx width).canonicalFreshKey_fresh original)) := by
  apply Store.store_eq_of_storage_reads
  intro shape input
  have sameInput : (placement ctx width).input (.storage input) =
      liftInput width (.storage input) := by
    change CInputRef.storage _ = CInputRef.storage _
    apply congrArg CInputRef.storage
    exact CStorageRef.storageRef_eq_of_key _ _ rfl
  have splitRead := (placement ctx width).contextEmbedding_input_read
    ((placement ctx width).store original).1
    ((placement ctx width).store original).2 (.storage input)
  have actualRead : original.read ((placement ctx width).input (.storage input)) =
      ((placement ctx width).store original).1.read (.storage input) := by
    simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using splitRead
  calc
    _ = original.read (liftInput width (.storage input)) := by
      exact actualRead.symm.trans (congrArg original.read sameInput)
    _ = _ := by
      symm
      simp only [liftInput, Store.read_popWorkspace_underWorkspace]

private lemma placement_store_read (width : Nat) (original : Store (context ctx width))
    {shape : CShape} (input : CInputRef ctx shape) :
    ((placement ctx width).store original).1.read input =
      original.read (liftInput width input) := by
  simpa only [liftInput, Store.read_popWorkspace_underWorkspace] using
    congrArg (fun localStore : Store ctx => localStore.read input)
      (placement_store_eq_popWorkspaces width original)

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution ClassicalRoutines ClassicalRoutines.CounterDispatch

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

private lemma initialized_read_other {width : Nat}
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    {shape : CShape} (observed : CInputRef ctx shape)
    (counterAvoids : counter.key ∉ observed.storageKeys)
    (testAvoids : test.key ∉ observed.storageKeys) (store : Store ctx) :
    (CounterDispatch.initializationStep (model := model) counter test store).1.read observed =
      store.read observed := by
  change ((store.applyOp (clearWordOp counter)).applyOp (clearBitOp test)).read observed = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (clearBitOp test) observed testAvoids,
    Store.read_applyOp_of_not_mem_storageKeys _ (clearWordOp counter) observed counterAvoids]

private lemma selected_read_other {width : Nat}
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    {shape : CShape} (observed : CInputRef ctx shape)
    (counterAvoids : counter.key ∉ observed.storageKeys)
    (testAvoids : test.key ∉ observed.storageKeys)
    (arms : List (Circuit model ctx ctx false)) (store : Store ctx) :
    (CounterDispatch.selectionStore
      (CounterDispatch.selectRecord (model := model) tag counter test arms store)).read observed =
        store.read observed := by
  induction arms generalizing store with
  | nil => rfl
  | cons arm rest ih =>
      let compared := Native.step (model := model) (allowAllocation := false)
        (CounterDispatch.compareOp tag counter test) store
      have comparedRead : compared.1.read observed = store.read observed :=
        Store.read_applyOp_of_not_mem_storageKeys store
          (CounterDispatch.compareOp tag counter test) observed testAvoids
      let increased := Native.step (model := model) (allowAllocation := false)
        (CounterDispatch.incrementOp counter) compared.1
      have increasedRead : increased.1.read observed = compared.1.read observed :=
        Store.read_applyOp_of_not_mem_storageKeys compared.1
          (CounterDispatch.incrementOp counter) observed counterAvoids
      have following := (ih increased.1).trans (increasedRead.trans comparedRead)
      rw [CounterDispatch.selectRecord]
      split
      · exact comparedRead
      · cases selected : CounterDispatch.selectRecord (model := model)
            tag counter test rest increased.1 with
        | missing after path =>
            dsimp only [increased, compared] at selected following
            simpa only [selected, CounterDispatch.selectionStore] using following
        | hit index before inject =>
            dsimp only [increased, compared] at selected following
            simpa only [selected, CounterDispatch.selectionStore] using following

private lemma size_record_read_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (CounterDispatch.Scope.sourceWidth capacity)))
    {shape : CShape} (observed : CInputRef ctx shape) (store : Store ctx) :
    let width := CounterDispatch.Scope.controlWidth capacity
    let tagged := store.pushWorkspace (CounterDispatch.Frame.tagKey ctx) (.unsignedWord width)
      ctx.canonicalFreshKey_fresh
    (BitWidth.Size.Scope.record (model := model) capacity
      (CounterDispatch.Scope.inputInTag capacity input)
      (CounterDispatch.Scope.tagInTag (ctx := ctx) capacity) tagged).1.read
        (observed.underWorkspace (CounterDispatch.Frame.tagKey ctx) (.unsignedWord width)
          ctx.canonicalFreshKey_fresh) = store.read observed := by
  have avoids : (CounterDispatch.Scope.tagInTag (ctx := ctx) capacity).key ∉
      (observed.underWorkspace (CounterDispatch.Frame.tagKey ctx)
        (.unsignedWord (CounterDispatch.Scope.controlWidth capacity))
        ctx.canonicalFreshKey_fresh).storageKeys := by
    change CounterDispatch.Frame.tagKey ctx ∉ _
    rw [CInputRef.storageKeys_underWorkspace]
    exact fun present => ctx.canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context observed present)
  have actual := BitWidth.Size.Scope.record_other (model := model) capacity
    (CounterDispatch.Scope.inputInTag capacity input)
    (CounterDispatch.Scope.tagInTag (ctx := ctx) capacity)
    (observed.underWorkspace (CounterDispatch.Frame.tagKey ctx)
      (.unsignedWord (CounterDispatch.Scope.controlWidth capacity)) ctx.canonicalFreshKey_fresh)
    avoids (store.pushWorkspace (CounterDispatch.Frame.tagKey ctx)
      (.unsignedWord (CounterDispatch.Scope.controlWidth capacity)) ctx.canonicalFreshKey_fresh)
  simpa only [Store.read_pushWorkspace_underWorkspace] using actual

/-- Real Size and native counter selection leave the selected child's complete local Store intact.
The actual selection result and its path injection remain unchanged, including a missing arm. -/
lemma prefix_local_store (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (CounterDispatch.Scope.sourceWidth capacity)))
    (arms : Fin (CounterDispatch.Scope.sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (store : Store ctx) :
    let width := CounterDispatch.Scope.controlWidth capacity
    let tagged := store.pushWorkspace (CounterDispatch.Frame.tagKey ctx) (.unsignedWord width)
      ctx.canonicalFreshKey_fresh
    let sized := BitWidth.Size.Scope.record (model := model) capacity
      (CounterDispatch.Scope.inputInTag capacity input)
      (CounterDispatch.Scope.tagInTag (ctx := ctx) capacity) tagged
    let opened := (sized.1.pushWorkspace (CounterDispatch.Frame.counterKey ctx width)
      (.unsignedWord width)
      (CounterDispatch.Frame.tagCtx ctx width).canonicalFreshKey_fresh).pushWorkspace
        (CounterDispatch.Frame.testKey ctx width) .bit
          (CounterDispatch.Frame.counterCtx ctx width).canonicalFreshKey_fresh
    let initialized := CounterDispatch.initializationStep (model := model)
      (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width) opened
    let selected := CounterDispatch.selectRecord (model := model)
      (readWord (CounterDispatch.Frame.tagRef ctx width))
      (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width)
      (List.ofFn (fun index => CounterDispatch.Frame.body width (arms index))) initialized.1
    ((CounterDispatch.Frame.placement ctx width).store
      (CounterDispatch.selectionStore selected)).1 = store := by
  let width := CounterDispatch.Scope.controlWidth capacity
  let tagged := store.pushWorkspace (CounterDispatch.Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let sized := BitWidth.Size.Scope.record (model := model) capacity
    (CounterDispatch.Scope.inputInTag capacity input)
    (CounterDispatch.Scope.tagInTag (ctx := ctx) capacity) tagged
  let opened := (sized.1.pushWorkspace (CounterDispatch.Frame.counterKey ctx width)
    (.unsignedWord width)
    (CounterDispatch.Frame.tagCtx ctx width).canonicalFreshKey_fresh).pushWorkspace
      (CounterDispatch.Frame.testKey ctx width) .bit
        (CounterDispatch.Frame.counterCtx ctx width).canonicalFreshKey_fresh
  let initialized := CounterDispatch.initializationStep (model := model)
    (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width) opened
  let selected := CounterDispatch.selectRecord (model := model)
    (readWord (CounterDispatch.Frame.tagRef ctx width))
    (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width)
    (List.ofFn (fun index => CounterDispatch.Frame.body width (arms index))) initialized.1
  apply Store.store_eq_of_storage_reads
  intro shape observed
  have counterAvoids : (CounterDispatch.Frame.counterRef ctx width).key ∉
      (CounterDispatch.Frame.liftInput width (.storage observed)).storageKeys :=
    CounterDispatch.Frame.liftInput_counterAvoids width (.storage observed)
  have testAvoids : (CounterDispatch.Frame.testRef ctx width).key ∉
      (CounterDispatch.Frame.liftInput width (.storage observed)).storageKeys :=
    CounterDispatch.Frame.liftInput_testAvoids width (.storage observed)
  have selectedRead := selected_read_other
    (readWord (CounterDispatch.Frame.tagRef ctx width))
    (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width)
    (CounterDispatch.Frame.liftInput width (.storage observed)) counterAvoids testAvoids
    (List.ofFn (fun index => CounterDispatch.Frame.body width (arms index))) initialized.1
  have initializedRead := initialized_read_other
    (CounterDispatch.Frame.counterRef ctx width) (CounterDispatch.Frame.testRef ctx width)
    (CounterDispatch.Frame.liftInput width (.storage observed)) counterAvoids testAvoids opened
  have openedRead : opened.read (CounterDispatch.Frame.liftInput width (.storage observed)) =
      sized.1.read ((CInputRef.storage observed).underWorkspace
        (CounterDispatch.Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh) := by
    simp only [opened, CounterDispatch.Frame.liftInput, Store.read_pushWorkspace_underWorkspace]
  have sizeRead := size_record_read_other (model := model) capacity input (.storage observed) store
  have projected := CounterDispatch.Frame.placement_store_read width
    (CounterDispatch.selectionStore selected) (.storage observed)
  exact projected.trans
    (selectedRead.trans (initializedRead.trans (openedRead.trans sizeRead)))

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
