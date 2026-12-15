/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Correctness
import all QuantumAlg.Components.Classical.BitWidth.Size.Semantics
import all QuantumAlg.Components.Classical.BitWidth.Size.Resources
import all QuantumAlg.Components.Classical.BitWidth.Size.Space
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Trace.Composition

/-!
# Two actual lexical bit cells around a paid binary-size extractor

The caller's output word remains a real output. Both auxiliary bits are
fresh actual workspaces, explicitly cleared by the inner program and then
popped. Existing source/output slots retain their exact roles and identities.
No dirty caller scratch is treated as a free zero or falsely restored.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size.Scope

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

abbrev foundKey {kind : ProblemKind} (ctx : RuntimeCtx kind) := ctx.canonicalFreshKey

abbrev foundCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) :=
  ctx.addWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh

abbrev flagKey {kind : ProblemKind} (ctx : RuntimeCtx kind) :=
  (foundCtx ctx).canonicalFreshKey

abbrev innerCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) :=
  (foundCtx ctx).addWorkspace (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

def foundRef {kind : ProblemKind} (ctx : RuntimeCtx kind) : CWriteRef (innerCtx ctx) .bit :=
  (CWriteRef.workspaceHead ctx (foundKey ctx) .bit ctx.canonicalFreshKey_fresh).underWorkspace
    (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

def flagRef {kind : ProblemKind} (ctx : RuntimeCtx kind) : CWriteRef (innerCtx ctx) .bit :=
  CWriteRef.workspaceHead (foundCtx ctx) (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

def liftInput {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) : CInputRef (innerCtx ctx) shape :=
  (input.underWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh).underWorkspace
    (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

def liftWrite {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (output : CWriteRef ctx shape) : CWriteRef (innerCtx ctx) shape :=
  (output.underWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh).underWorkspace
    (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

lemma liftInput_keys {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) : (liftInput input).storageKeys = input.storageKeys := by
  rw [liftInput, CInputRef.storageKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]

lemma found_avoids {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) : (foundRef ctx).key ∉ (liftInput input).storageKeys := by
  change foundKey ctx ∉ (liftInput input).storageKeys
  rw [liftInput_keys]
  exact fun present => ctx.canonicalFreshKey_fresh (input.storageKeys_subset_context present)

lemma flag_avoids {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) : (flagRef ctx).key ∉ (liftInput input).storageKeys := by
  change flagKey ctx ∉ (liftInput input).storageKeys
  rw [liftInput_keys]
  intro present
  apply (foundCtx ctx).canonicalFreshKey_fresh
  apply (input.underWorkspace (foundKey ctx) .bit
    ctx.canonicalFreshKey_fresh).storageKeys_subset_context
  rw [CInputRef.storageKeys_underWorkspace]
  exact present

lemma found_flag_different {kind : ProblemKind} (ctx : RuntimeCtx kind) :
    (foundRef ctx).key ≠ (flagRef ctx).key := by
  change foundKey ctx ≠ flagKey ctx
  intro same
  apply (foundCtx ctx).canonicalFreshKey_fresh
  change flagKey ctx ∈ (foundCtx ctx).keys
  rw [← same]
  exact (CInputRef.storage
    (CStorageRef.workspaceHead ctx (foundKey ctx) .bit
      ctx.canonicalFreshKey_fresh)).storageKeys_subset_context
      (by exact List.mem_singleton_self _)

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

omit [BitWord.Selected model] in
lemma separate (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (different : tag.key ∉ input.storageKeys) :
    Separate capacity (liftInput input) (liftWrite tag) (foundRef ctx) (flagRef ctx) := by
  refine ⟨?_, found_avoids input, flag_avoids input, ?_, ?_, found_flag_different ctx⟩
  · change tag.key ∉ (liftInput input).storageKeys
    rw [liftInput_keys]
    exact different
  · change (foundRef ctx).key ≠ tag.key
    have actual := found_avoids (readWord tag)
    change (foundRef ctx).key ∉ (liftInput (readWord tag)).storageKeys at actual
    rw [liftInput_keys] at actual
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using actual
  · change (flagRef ctx).key ≠ tag.key
    have actual := flag_avoids (readWord tag)
    rw [liftInput_keys] at actual
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using actual

/-- The fixed body contains the same actual paid extractor on the two fresh physical cells. -/
def body (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) :
    Circuit model (innerCtx ctx) (innerCtx ctx) :=
  Size.circuit capacity (liftInput input) (liftWrite tag) (foundRef ctx) (flagRef ctx)

/-- One real nested lexical allocation owns and pops exactly the two bit cells. -/
def code (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) : Circuit model ctx ctx :=
  .workspace ctx (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
    (.workspace (foundCtx ctx) (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh
      (body capacity input tag))

def pushed (store : Store ctx) : Store (innerCtx ctx) :=
  (store.pushWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh).pushWorkspace
    (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh

def record (capacity : Nat) (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (store : Store ctx) :
    Store ctx × (code (model := model) capacity input tag).Path :=
  let result := Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx) (pushed store)
  (Store.popWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
    (Store.popWorkspace (flagKey ctx) .bit
      (foundCtx ctx).canonicalFreshKey_fresh result.1), result.2)

omit [BitWord.Selected model] in
lemma pushed_read {shape : CShape} (input : CInputRef ctx shape) (store : Store ctx) :
    (pushed store).read (liftInput input) = store.read input := by
  rw [pushed, liftInput, Store.read_pushWorkspace_underWorkspace,
    Store.read_pushWorkspace_underWorkspace]

lemma record_read (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (different : tag.key ∉ input.storageKeys) (store : Store ctx) :
    ((record (model := model) capacity input tag store).1.read (readWord tag)).toNat =
      (store.read input).toNat.size := by
  change ((Store.popWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
    (Store.popWorkspace (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh
      (Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
        (foundRef ctx) (flagRef ctx) (pushed store)).1)).read (readWord tag)).toNat = _
  rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace]
  have actual := Size.circuit_read capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx) (separate capacity input tag different) (pushed store)
  rw [pushed_read] at actual
  exact actual

lemma code_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) capacity input tag).execute environment Reference state =
      State.popWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
        (State.popWorkspace (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh
          ((body capacity input tag).execute environment Reference
            ((state.pushWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh).pushWorkspace
              (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh))) := by
  unfold code
  rw [Circuit.execute_workspace, Circuit.execute_workspace]


lemma record_other (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) {shape : CShape}
    (observed : CInputRef ctx shape) (different : tag.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (record (model := model) capacity input tag store).1.read observed = store.read observed := by
  change (Store.popWorkspace (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
    (Store.popWorkspace (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh
      (Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
        (foundRef ctx) (flagRef ctx) (pushed store)).1)).read observed = _
  rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace]
  have actual := Size.circuit_read_other capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx) (liftInput observed)
    (by change tag.key ∉ (liftInput observed).storageKeys; rw [liftInput_keys]; exact different)
    (found_avoids observed) (flag_avoids observed) (pushed store)
  exact actual.trans (pushed_read observed store)

lemma body_scratch_zero (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (store : Store ctx) :
    ((Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
      (foundRef ctx) (flagRef ctx) (pushed store)).1.read (readBit (foundRef ctx))).toBool = false ∧
    ((Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
      (foundRef ctx) (flagRef ctx) (pushed store)).1.read (readBit (flagRef ctx))).toBool = false :=
  Size.circuit_scratch_zero capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx) (found_flag_different ctx) (pushed store)

/-- The actual scope retains its exact record, hidden state and arbitrary reference. -/
lemma code_record_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) capacity input tag).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := record (model := model) capacity input tag entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let innerCode : Circuit model (foundCtx ctx) (foundCtx ctx) :=
    .workspace (foundCtx ctx) (flagKey ctx) .bit (foundCtx ctx).canonicalFreshKey_fresh
      (body capacity input tag)
  let bodyRecord := Size.circuitStep (model := model) capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx)
  let innerRecord := Circuit.workspaceStoreRecord (flagKey ctx) .bit
    (foundCtx ctx).canonicalFreshKey_fresh (body capacity input tag) bodyRecord
  have innerEquation : ∀ (reference : Register) {history : Type} [Fintype history]
      (initial : State (foundCtx ctx) reference (model.HiddenState × history)),
      innerCode.execute environment reference initial = initial.mapClassical (fun entry =>
        let result := innerRecord entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
    intro reference history _ initial
    exact Circuit.execute_workspaceStoreRecord environment (flagKey ctx) .bit
      (foundCtx ctx).canonicalFreshKey_fresh (body capacity input tag) bodyRecord
      (fun reference _ _ initial =>
        Size.circuit_execute capacity (liftInput input) (liftWrite tag)
          (foundRef ctx) (flagRef ctx) environment reference initial) reference initial
  have actual := Circuit.execute_workspaceStoreRecord environment (foundKey ctx) .bit
    ctx.canonicalFreshKey_fresh innerCode innerRecord
    (fun reference _ _ initial => innerEquation reference initial) Reference state
  exact actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

lemma code_syntax (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) :
    SyntaxNodes (code (model := model) capacity input tag)
      (11 + wordWidth capacity * (4 * tagWidth capacity + 14)) := by
  have actual := SyntaxNodes.workspace ctx (foundKey ctx) .bit ctx.canonicalFreshKey_fresh
    (SyntaxNodes.workspace (foundCtx ctx) (flagKey ctx) .bit
      (foundCtx ctx).canonicalFreshKey_fresh
      (Size.circuit_syntax capacity (liftInput input) (liftWrite tag)
        (foundRef ctx) (flagRef ctx)))
  convert actual using 1 <;> first | rfl | omega

lemma code_classical_weight (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (path : (code (model := model) capacity input tag).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code (model := model) capacity input tag).resourcePool path) ≤
      4 * wordWidth capacity + 4 + wordWidth capacity * (2 * tagWidth capacity + 1) :=
  Size.circuit_classical_weight capacity (liftInput input) (liftWrite tag)
    (foundRef ctx) (flagRef ctx) path

/-- Every complete resident context is counted, including the two live lexical bit cells. -/
lemma code_resident (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (path : (code (model := model) capacity input tag).Path) :
    (code (model := model) capacity input tag).peakResidentSpace path =
      SpacePool.ofShape .bit + (SpacePool.ofShape .bit + ctx.residentSpace) := by
  unfold code body at path ⊢
  rw [Circuit.peakResidentSpace_workspace, Circuit.peakResidentSpace_workspace]
  change SpacePool.max ctx.residentSpace
    (SpacePool.max (foundCtx ctx).residentSpace
      ((Size.circuit (model := model) capacity (liftInput input) (liftWrite tag)
        (foundRef ctx) (flagRef ctx)).peakResidentSpace path)) = _
  rw [Size.circuit_resident]
  apply SpacePool.ext
  intro axis
  change max (ctx.residentSpace axis)
    (max (SpacePool.ofShape .bit axis + ctx.residentSpace axis)
      (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape .bit axis + ctx.residentSpace axis))) = _
  change _ = SpacePool.ofShape .bit axis +
    (SpacePool.ofShape .bit axis + ctx.residentSpace axis)
  omega

lemma code_auxiliary (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (path : (code (model := model) capacity input tag).Path) :
    (code (model := model) capacity input tag).peakAuxiliarySpace path =
      SpacePool.ofShape .bit + (SpacePool.ofShape .bit + ctx.auxiliarySpace) := by
  unfold code body at path ⊢
  rw [Circuit.peakAuxiliarySpace_workspace, Circuit.peakAuxiliarySpace_workspace]
  change SpacePool.max ctx.auxiliarySpace
    (SpacePool.max (foundCtx ctx).auxiliarySpace
      ((Size.circuit (model := model) capacity (liftInput input) (liftWrite tag)
        (foundRef ctx) (flagRef ctx)).peakAuxiliarySpace path)) = _
  rw [Size.circuit_auxiliary]
  apply SpacePool.ext
  intro axis
  change max (ctx.auxiliarySpace axis)
    (max (SpacePool.ofShape .bit axis + ctx.auxiliarySpace axis)
      (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape .bit axis + ctx.auxiliarySpace axis))) = _
  change _ = SpacePool.ofShape .bit axis +
    (SpacePool.ofShape .bit axis + ctx.auxiliarySpace axis)
  omega

lemma code_resident_bits (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity)))
    (path : (code (model := model) capacity input tag).Path) :
    SpacePool.count .classicalBits
      ((code (model := model) capacity input tag).peakResidentSpace path) =
      SpacePool.count .classicalBits ctx.residentSpace + 2 := by
  rw [code_resident]
  simp only [SpacePool.count_add, SpacePool.count_classicalBits_ofShape, CShape.bitWidth]
  omega

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size.Scope
