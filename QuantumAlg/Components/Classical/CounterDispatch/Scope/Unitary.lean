/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Support
import all QuantumAlg.Components.Classical.CounterDispatch.Selected.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Full paid scope execution through its selected unitary child

This equation keeps the actual Size execution, native initialization, complete
selection record, native cleanup and all three workspace pops. Only the reached
existing child uses its unitary semantic contract. No second scope executor or
record function is introduced; the complete original records remain explicit.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Finish the actual prefix with its reached child's actual record, retaining every path. -/
private def selectedRecord {width : Nat}
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (arms : List (Circuit model ctx ctx false))
    (records : (index : Fin arms.length) → Store ctx → Store ctx × (arms.get index).Path)
    (store : Store ctx) : Store ctx × (chain tag counter test arms).Path :=
  match selectRecord (model := model) tag counter test arms store with
  | .missing after path => (after, path)
  | .hit index before inject =>
      let actual := records index before
      (actual.1, inject actual.2)

/-- The full actual paid scope keeps every path around the selected child's constant unitary. -/
lemma code_execute_unitary_record (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (records : (index : Fin (List.ofFn (fun i => Frame.body (controlWidth capacity)
        (arms i))).length) → Store (Frame.context ctx (controlWidth capacity)) →
      Store (Frame.context ctx (controlWidth capacity)) ×
        ((List.ofFn (fun i => Frame.body (controlWidth capacity) (arms i))).get index).Path)
    (environment : model.Environment) (Reference : Register)
    (value : Fin (2 ^ sourceWidth capacity))
    (operator : UnitaryOperator ctx.register) (property : Store ctx → Prop)
    (children : ∀ (index : Fin (List.ofFn (fun i =>
        Frame.body (controlWidth capacity) (arms i))).length), index.val = value.val.size →
      ∀ {ChildHistory : Type} [Fintype ChildHistory]
        (incoming : State (Frame.context ctx (controlWidth capacity)) Reference
          (model.HiddenState × ChildHistory)),
        (∀ entry, 0 < (incoming.block entry).mass →
          property (((Frame.placement ctx (controlWidth capacity)).store entry.1).1)) →
        ((List.ofFn (fun i => Frame.body (controlWidth capacity) (arms i))).get index).execute
          environment Reference incoming =
          (incoming.applyUnitary fun _ => UnitaryOperator.prodTensor operator
            (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let actual := records index entry.1
              (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toNat = value.val)
    (supported : ∀ entry, 0 < (state.block entry).mass → property entry.1) :
    let width := controlWidth capacity
    let tag := readWord (Frame.tagRef ctx width)
    let counter := Frame.counterRef ctx width
    let test := Frame.testRef ctx width
    let loaded := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
      (tagInTag (ctx := ctx) capacity)).execute environment Reference
        (state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh)
    let opened := counterState capacity Reference loaded
    let initialized := (initialization (model := model) counter test).execute
      environment Reference opened
    let recorded := (initialized.applyUnitary fun _ => UnitaryOperator.prodTensor operator
      (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
        let actual := selectedRecord tag counter test
          (List.ofFn (fun i => Frame.body width (arms i))) records entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2))))
    let cleaned := ((cleanup (model := model) counter test).execute environment Reference
      recorded).mapHistory (fun record =>
        (record.1, (record.2.1.1.1, (record.2.1.1.2, (record.2.1.2, record.2.2)))))
    let closed := State.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
      (Frame.tagCtx ctx width).canonicalFreshKey_fresh
      (State.popWorkspace (Frame.testKey ctx width) .bit
        (Frame.counterCtx ctx width).canonicalFreshKey_fresh cleaned)
    let clear := Native.leaf (model := model) (allowAllocation := true)
      (clearWordOp (tagInTag (ctx := ctx) capacity))
    (code capacity input arms).execute environment Reference state =
      State.popWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh
        ((clear.execute environment Reference closed).mapHistory (fun history =>
          (history.1, (history.2.1.1.1,
            (history.2.1.1.2, (history.2.1.2, history.2.2)))))) := by
  let width := controlWidth capacity
  let tag := readWord (Frame.tagRef ctx width)
  let counter := Frame.counterRef ctx width
  let test := Frame.testRef ctx width
  let tagged := state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let loaded := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity)).execute environment Reference tagged
  let opened := counterState capacity Reference loaded
  let initialized := (initialization (model := model) counter test).execute
    environment Reference opened
  let localProperty := fun store : Store (Frame.context ctx width) =>
    property (((Frame.placement ctx width).store store).1)
  have comparePreserves : ∀ store, localProperty store →
      localProperty (store.applyOp (compareOp tag counter test)) := by
    intro store allowed
    have preserved : ((Frame.placement ctx width).store
        (store.applyOp (compareOp tag counter test))).1 =
        ((Frame.placement ctx width).store store).1 := by
      apply Store.store_eq_of_storage_reads
      intro shape observed
      rw [Frame.placement_store_read, Frame.placement_store_read]
      exact Store.read_applyOp_of_not_mem_storageKeys store _
        (Frame.liftInput width (.storage observed))
        (Frame.liftInput_testAvoids width (.storage observed))
    exact Eq.mp (congrArg property preserved.symm) allowed
  have incrementPreserves : ∀ store, localProperty store →
      localProperty (store.applyOp (incrementOp counter)) := by
    intro store allowed
    have preserved : ((Frame.placement ctx width).store
        (store.applyOp (incrementOp counter))).1 =
        ((Frame.placement ctx width).store store).1 := by
      apply Store.store_eq_of_storage_reads
      intro shape observed
      rw [Frame.placement_store_read, Frame.placement_store_read]
      exact Store.read_applyOp_of_not_mem_storageKeys store _
        (Frame.liftInput width (.storage observed))
        (Frame.liftInput_counterAvoids width (.storage observed))
    exact Eq.mp (congrArg property preserved.symm) allowed
  have taggedFixed := taggedInput_size capacity input Reference value state fixed
  have loadedFixed := sizeTag_supported capacity input environment Reference value.val.size
    tagged taggedFixed
  have openedFixed := counterState_tag capacity Reference value.val.size loaded loadedFixed
  have initializedFixed := initialization_supported tag counter test
    (Frame.separate ctx width) environment Reference value.val.size opened openedFixed
  have initializedSupported := prefix_local_supported capacity input environment Reference
    state property supported
  have bounded : value.val.size ≤ sourceWidth capacity := Nat.size_le.mpr value.isLt
  have fits : value.val.size < 2 ^ width := by
    have capacityFits := sourceWidth_fits capacity
    exact lt_of_le_of_lt bounded capacityFits
  have selected := selectedExecution_unitary_record tag counter test (Frame.separate ctx width)
    environment Reference value.val.size fits localProperty comparePreserves incrementPreserves
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
    (List.ofFn (fun i => Frame.body width (arms i))) records 0
    (fun index reached => children index (by simpa only [Nat.zero_add] using reached))
    initialized initializedFixed initializedSupported (Nat.zero_le _) (by
      simp only [List.length_ofFn, Nat.sub_zero]
      omega)
  rw [code_execute_selected capacity input arms environment Reference value state fixed]
  dsimp only [selectedCounterExecution, selectedInnerExecution]
  apply congrArg
    (fun after : State (Frame.context ctx width) Reference
        (model.HiddenState ×
          (((History × (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
            (tagInTag (ctx := ctx) capacity)).Path) ×
              (initialization (model := model) counter test).Path) ×
                (chain tag counter test (List.ofFn (fun i => Frame.body width (arms i)))).Path)) =>
      State.popWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh
        (((Native.leaf (model := model) (allowAllocation := true)
          (clearWordOp (tagInTag (ctx := ctx) capacity))).execute environment Reference
            (State.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
              (Frame.tagCtx ctx width).canonicalFreshKey_fresh
              (State.popWorkspace (Frame.testKey ctx width) .bit
                (Frame.counterCtx ctx width).canonicalFreshKey_fresh
                (((cleanup (model := model) counter test).execute environment Reference
                  after).mapHistory (fun record =>
                    (record.1, (record.2.1.1.1,
                      (record.2.1.1.2, (record.2.1.2, record.2.2))))))))).mapHistory
          (fun record => (record.1, (record.2.1.1.1,
            (record.2.1.1.2, (record.2.1.2, record.2.2)))))))
  refine selected.trans (ExecutionState.executionState_mapClassical_congr _ ?_)
  funext entry
  dsimp only [selectedRecord]
  cases selectRecord (model := model) tag counter test
    (List.ofFn (fun i => Frame.body width (arms i))) entry.1 <;> rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
