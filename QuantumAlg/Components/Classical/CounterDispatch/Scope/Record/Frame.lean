/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Record
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Unitary
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Store
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Record
import all QuantumAlg.Components.Classical.CounterDispatch.Endpoint
import all QuantumAlg.Components.Classical.CounterDispatch.Native
import all QuantumAlg.Components.Classical.BitWidth.Size.Scope
import all QuantumAlg.Core.Execution.Classical.Workspace

/-!
# Complete structural reads through the actual paid dispatch record

The real Size and counter prefix supplies the pre-arm Store. A hit consumes the
actual child's returned Store; a missing arm keeps the actual selection Store.
The original cleanup and three workspace exits then preserve the same full
structural read. No supported modulus or final-value certificate is required.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

noncomputable section

open Execution

/-- Replacing the local component retains precisely its complete lifted read in the real frame. -/
lemma placement_store_replace_read {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width : Nat) (store : Store (context ctx width)) (replacement : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape) :
    ((placement ctx width).store.symm
      (replacement, ((placement ctx width).store store).2)).read (liftInput width observed) =
      replacement.read observed := by
  simpa only [Equiv.apply_symm_apply] using
    (placement_store_read width ((placement ctx width).store.symm
      (replacement, ((placement ctx width).store store).2)) observed).symm

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

private lemma selectedRecord_read {width : Nat}
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (arms : List (Circuit model ctx ctx false))
    (records : (index : Fin arms.length) → Store ctx → Store ctx × (arms.get index).Path)
    {shape : CShape} (observed : CInputRef ctx shape)
    (preserves : ∀ index store, (records index store).1.read observed = store.read observed)
    (store : Store ctx) :
    (selectedRecord tag counter test arms records store).1.read observed =
      (selectionStore (selectRecord (model := model)
        tag counter test arms store)).read observed := by
  unfold selectedRecord
  cases selected : selectRecord (model := model) tag counter test arms store with
  | missing after path => rfl
  | hit index before inject => exact preserves index before

private lemma returned_read (width : Nat) (store : Store (Frame.context ctx width))
    {shape : CShape} (observed : CInputRef ctx shape) :
    let cleaned := cleanupStep (model := model)
      (Frame.counterRef ctx width) (Frame.testRef ctx width) store
    let closed := Store.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
      (Frame.tagCtx ctx width).canonicalFreshKey_fresh
      (Store.popWorkspace (Frame.testKey ctx width) .bit
        (Frame.counterCtx ctx width).canonicalFreshKey_fresh cleaned.1)
    let cleared := Native.step (model := model) (allowAllocation := true)
      (clearWordOp (CWriteRef.workspaceHead ctx (Frame.tagKey ctx)
        (.unsignedWord width) ctx.canonicalFreshKey_fresh)) closed
    (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord width)
      ctx.canonicalFreshKey_fresh cleared.1).read observed =
        store.read (Frame.liftInput width observed) := by
  let cleaned := cleanupStep (model := model)
    (Frame.counterRef ctx width) (Frame.testRef ctx width) store
  let closed := Store.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
    (Frame.tagCtx ctx width).canonicalFreshKey_fresh
    (Store.popWorkspace (Frame.testKey ctx width) .bit
      (Frame.counterCtx ctx width).canonicalFreshKey_fresh cleaned.1)
  let lifted := observed.underWorkspace (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  have tagAvoids : (Frame.tagKey ctx) ∉ lifted.storageKeys := by
    rw [CInputRef.storageKeys_underWorkspace]
    exact fun present => ctx.canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context observed present)
  have clearRead := Store.read_applyOp_of_not_mem_storageKeys closed
    (clearWordOp (CWriteRef.workspaceHead ctx (Frame.tagKey ctx)
      (.unsignedWord width) ctx.canonicalFreshKey_fresh)) lifted tagAvoids
  have cleanedRead : cleaned.1.read (Frame.liftInput width observed) =
      store.read (Frame.liftInput width observed) := by
    change ((store.applyOp (clearBitOp (Frame.testRef ctx width))).applyOp
      (clearWordOp (Frame.counterRef ctx width))).read (Frame.liftInput width observed) = _
    rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _
        (Frame.liftInput_counterAvoids width observed),
      Store.read_applyOp_of_not_mem_storageKeys _ _ _
        (Frame.liftInput_testAvoids width observed)]
  have closedRead : closed.read lifted = cleaned.1.read (Frame.liftInput width observed) := by
    simp only [closed, lifted, Frame.liftInput, Store.read_popWorkspace_underWorkspace]
  exact (Store.read_popWorkspace_underWorkspace (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh _ observed).trans
      (clearRead.trans (closedRead.trans cleanedRead))

/-- The complete actual scope record preserves any structural read preserved by every real child. -/
lemma record_read (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (records : (index : Fin (List.ofFn (fun i => Frame.body (controlWidth capacity)
        (arms i))).length) → Store (Frame.context ctx (controlWidth capacity)) →
      Store (Frame.context ctx (controlWidth capacity)) ×
        ((List.ofFn (fun i => Frame.body (controlWidth capacity) (arms i))).get index).Path)
    {shape : CShape} (observed : CInputRef ctx shape)
    (preserves : ∀ index store, (records index store).1.read
      (Frame.liftInput (controlWidth capacity) observed) =
        store.read (Frame.liftInput (controlWidth capacity) observed))
    (store : Store ctx) :
    (record capacity input arms records store).1.read observed = store.read observed := by
  let width := controlWidth capacity
  let sized := BitWidth.Size.Scope.record (model := model) capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity)
    (store.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh)
  let opened := (sized.1.pushWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
    (Frame.tagCtx ctx width).canonicalFreshKey_fresh).pushWorkspace
      (Frame.testKey ctx width) .bit (Frame.counterCtx ctx width).canonicalFreshKey_fresh
  let initialized := initializationStep (model := model)
    (Frame.counterRef ctx width) (Frame.testRef ctx width) opened
  let framed := List.ofFn (fun i => Frame.body width (arms i))
  let selected := selectRecord (model := model) (readWord (Frame.tagRef ctx width))
    (Frame.counterRef ctx width) (Frame.testRef ctx width) framed initialized.1
  let completed := selectedRecord (readWord (Frame.tagRef ctx width))
    (Frame.counterRef ctx width) (Frame.testRef ctx width) framed records initialized.1
  have childRead := selectedRecord_read (readWord (Frame.tagRef ctx width))
    (Frame.counterRef ctx width) (Frame.testRef ctx width) framed records
    (Frame.liftInput width observed) preserves initialized.1
  have projected := Frame.placement_store_read width (selectionStore selected) observed
  have prefixRead := congrArg (fun localStore : Store ctx => localStore.read observed)
    (prefix_local_store (model := model) capacity input arms store)
  have returned := returned_read (model := model) width completed.1 observed
  exact returned.trans (childRead.trans (projected.symm.trans prefixRead))

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
