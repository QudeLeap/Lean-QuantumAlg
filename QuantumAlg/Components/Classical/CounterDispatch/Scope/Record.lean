/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Unitary
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Selected
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Components.Classical.CounterDispatch.Record
import all QuantumAlg.Components.Classical.CounterDispatch.Circuit
import all QuantumAlg.Components.Classical.CounterDispatch.Endpoint
import all QuantumAlg.Components.Classical.CounterDispatch.Native
import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.BitWidth.Size.Scope
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# One complete record of the existing paid counter scope

The record composes the existing Size, native initialization, actual selection,
child, cleanup and workspace records. It is fixed before the input modulus,
environment, external Reference or state is supplied. Both hit and missing
selection paths remain. Support only proves the unitary; it never selects a
record function or constructs a runtime circuit.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

variable (capacity : Nat)
  (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
  (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
  (records : (index : Fin (List.ofFn (fun i => Frame.body (controlWidth capacity)
      (arms i))).length) → Store (Frame.context ctx (controlWidth capacity)) →
    Store (Frame.context ctx (controlWidth capacity)) ×
      ((List.ofFn (fun i => Frame.body (controlWidth capacity) (arms i))).get index).Path)

/-- The fixed scope record uses only genuine component records and real workspace entry/exit. -/
def record (store : Store ctx) : Store ctx × (code capacity input arms).Path :=
  let width := controlWidth capacity
  let sized := BitWidth.Size.Scope.record (model := model) capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity)
    (store.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh)
  let opened := (sized.1.pushWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
    (Frame.tagCtx ctx width).canonicalFreshKey_fresh).pushWorkspace
      (Frame.testKey ctx width) .bit (Frame.counterCtx ctx width).canonicalFreshKey_fresh
  let initialized := initializationStep (model := model)
    (Frame.counterRef ctx width) (Frame.testRef ctx width) opened
  let selected := selectedRecord (readWord (Frame.tagRef ctx width))
    (Frame.counterRef ctx width) (Frame.testRef ctx width)
    (List.ofFn (fun i => Frame.body width (arms i))) records initialized.1
  let cleaned := cleanupStep (model := model)
    (Frame.counterRef ctx width) (Frame.testRef ctx width) selected.1
  let closed := Store.popWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
    (Frame.tagCtx ctx width).canonicalFreshKey_fresh
    (Store.popWorkspace (Frame.testKey ctx width) .bit
      (Frame.counterCtx ctx width).canonicalFreshKey_fresh cleaned.1)
  let cleared := Native.step (model := model) (allowAllocation := true)
    (clearWordOp (tagInTag (ctx := ctx) capacity)) closed
  (Store.popWorkspace (Frame.tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh cleared.1,
    (sized.2, ((initialized.2, (selected.2, cleaned.2)), cleared.2)))

/-- The genuine paid classical prefix produces one complete Store and both real paths. -/
private lemma initialized_execute_record
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    let width := controlWidth capacity
    let loaded := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
      (tagInTag (ctx := ctx) capacity)).execute environment Reference
        (state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width)
          ctx.canonicalFreshKey_fresh)
    (initialization (model := model) (Frame.counterRef ctx width) (Frame.testRef ctx width)).execute
      environment Reference (counterState capacity Reference loaded) =
      state.mapClassical (fun entry =>
        let sized := BitWidth.Size.Scope.record (model := model) capacity
          (inputInTag capacity input)
          (tagInTag (ctx := ctx) capacity)
          (entry.1.pushWorkspace (Frame.tagKey ctx) (.unsignedWord width)
            ctx.canonicalFreshKey_fresh)
        let opened := (sized.1.pushWorkspace (Frame.counterKey ctx width) (.unsignedWord width)
          (Frame.tagCtx ctx width).canonicalFreshKey_fresh).pushWorkspace
            (Frame.testKey ctx width) .bit (Frame.counterCtx ctx width).canonicalFreshKey_fresh
        let initialized := initializationStep (model := model)
          (Frame.counterRef ctx width) (Frame.testRef ctx width) opened
        (initialized.1, (entry.2.1, ((entry.2.2, sized.2), initialized.2)))) := by
  dsimp only
  erw [initialization_execute, BitWidth.Size.Scope.code_record_execute]
  dsimp only [counterState, State.pushWorkspace]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  refine ExecutionState.executionState_mapClassical_congr
    (C := Store ctx × (model.HiddenState × History))
    (R := Register.prod ctx.register Reference) state ?_
  funext entry
  rfl

/-- The supported scope theorem yields one complete record and its proved unitary. -/
lemma code_hasStoreUnitaryRecordOn
    (environment : model.Environment) (value : Fin (2 ^ sourceWidth capacity))
    (operator : UnitaryOperator ctx.register) (property : Store ctx → Prop)
    (children : ∀ (index : Fin (List.ofFn (fun i =>
        Frame.body (controlWidth capacity) (arms i))).length), index.val = value.val.size →
      Circuit.HasStoreUnitaryRecordOn
        (fun store => property (((Frame.placement ctx (controlWidth capacity)).store store).1))
        ((List.ofFn (fun i => Frame.body (controlWidth capacity) (arms i))).get index)
        (records index) (fun _ => operator) environment) :
    Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read input).toNat = value.val ∧ property store)
      (code capacity input arms) (record capacity input arms records)
      (fun _ => operator) environment := by
  intro Reference History historyFinite state supported
  have actual := code_execute_unitary_record capacity input arms records environment Reference
    value operator property
    (fun index reached _ _ incoming allowed => by
      exact children index reached Reference incoming allowed)
    state (fun entry positive => (supported entry positive).1)
    (fun entry positive => (supported entry positive).2)
  unfold Circuit.ExecutesStoreUnitaryRecord
  refine actual.trans ?_
  dsimp only
  erw [Native.leaf_execute, cleanup_execute,
    initialized_execute_record capacity input environment Reference state]
  dsimp only [State.popWorkspace, State.mapHistory]
  erw [ExecutionState.applyUnitary_mapClassical_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  erw [ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod ctx.register Reference) (result := inferInstance)]
  dsimp only [Function.comp_def]
  refine ExecutionState.executionState_mapClassical_congr
    (C := Store ctx × (model.HiddenState × History))
    (D := Store ctx × (model.HiddenState × (History × (code capacity input arms).Path)))
    (state.applyUnitary fun _ => UnitaryOperator.prodTensor operator
      (1 : UnitaryOperator Reference)) ?_
  funext entry
  dsimp only [record]
  rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
