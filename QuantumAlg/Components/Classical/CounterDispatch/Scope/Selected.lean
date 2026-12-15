/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Semantics
import all QuantumAlg.Components.Classical.CounterDispatch.Selected.Code

/-!
# Actual framed child selection through the owning workspace scope

These State functions specify the existing fixed program's complete quantum
execution. They build no Circuit from a Store or value. The real source remains
in the child's payload; only tag/counter/test are fresh protected controls.
The source-fiber theorem permits an arbitrary subnormalized quantum state,
Reference, hidden service and prior History on each supported classical input.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

omit [BitWord.Selected model] in
/-- A real workspace entry preserves every original typed read on supported blocks. -/
lemma pushed_read_supported {shape : CShape} (key : StorageKey) (added : CShape)
    (fresh : key ∉ ctx.keys) (input : CInputRef ctx shape)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (property : CShape.Value shape → Prop)
    (fixed : ∀ entry, 0 < (state.block entry).mass → property (entry.1.read input))
    (result : Store (ctx.addWorkspace key added fresh) × (model.HiddenState × History))
    (positive : 0 < ((state.pushWorkspace key added fresh).block result).mass) :
    property (result.1.read (input.underWorkspace key added fresh)) := by
  have represented : state.pushWorkspace key added fresh =
      state.mapClassical (fun entry => (entry.1.pushWorkspace key added fresh, entry.2)) := by
    unfold State.pushWorkspace
    congr 1
    exact Subsingleton.elim _ _
  rw [represented] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry => (entry.1.pushWorkspace key added fresh, entry.2)) result).mp positive
  have stored : original.1.pushWorkspace key added fresh = result.1 := congrArg Prod.fst same
  rw [← stored, Store.read_pushWorkspace_underWorkspace]
  exact fixed original supported

/-- Mathematical execution of the same native prefix, selected fixed child and real cleanup. -/
def selectedInnerExecution (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) (target : Nat)
    {History : Type} [Fintype History]
    (state : State (Frame.context ctx (controlWidth capacity)) Reference
      (model.HiddenState × History)) :
    State (Frame.context ctx (controlWidth capacity)) Reference
      (model.HiddenState × (History × (inner capacity arms).Path)) :=
  let tag := readWord (Frame.tagRef ctx (controlWidth capacity))
  let counter := Frame.counterRef ctx (controlWidth capacity)
  let test := Frame.testRef ctx (controlWidth capacity)
  let framed := fun index => Frame.body (controlWidth capacity) (arms index)
  ((CounterDispatch.cleanup (model := model) counter test).execute environment Reference
    (selectedExecution tag counter test environment Reference target (List.ofFn framed) 0
      ((initialization (model := model) counter test).execute
        environment Reference state))).mapHistory (fun record =>
          (record.1, (record.2.1.1.1,
            (record.2.1.1.2, (record.2.1.2, record.2.2)))))

lemma inner_execute_selected (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (target : Nat) (bounded : target ≤ sourceWidth capacity)
    (state : State (Frame.context ctx (controlWidth capacity)) Reference
      (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (readWord (Frame.tagRef ctx (controlWidth capacity)))).toNat = target) :
    (inner capacity arms).execute environment Reference state =
      selectedInnerExecution capacity arms environment Reference target state := by
  exact CounterDispatch.code_execute_selected (sourceWidth capacity)
    (readWord (Frame.tagRef ctx (controlWidth capacity)))
    (Frame.counterRef ctx (controlWidth capacity)) (Frame.testRef ctx (controlWidth capacity))
    (Frame.separate ctx (controlWidth capacity)) (sourceWidth_fits capacity)
    (fun index => Frame.body (controlWidth capacity) (arms index))
    environment Reference target bounded state fixed

/-- Only the two actual existing classical entries are pushed before the fixed inner program. -/
def counterState (capacity : Nat) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History)) :
    State (Frame.context ctx (controlWidth capacity)) Reference (model.HiddenState × History) :=
  (state.pushWorkspace (Frame.counterKey ctx (controlWidth capacity))
    (.unsignedWord (controlWidth capacity))
    (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh).pushWorkspace
      (Frame.testKey ctx (controlWidth capacity)) .bit
      (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh

omit [BitWord.Selected model] in
lemma counterState_tag (capacity : Nat) (Reference : Register)
    {History : Type} [Fintype History] (target : Nat)
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (readWord (tagInTag (ctx := ctx) capacity))).toNat = target)
    (result : Store (Frame.context ctx (controlWidth capacity)) × (model.HiddenState × History))
    (positive : 0 < ((counterState capacity Reference state).block result).mass) :
    (result.1.read (readWord (Frame.tagRef ctx (controlWidth capacity)))).toNat = target := by
  apply pushed_read_supported (Frame.testKey ctx (controlWidth capacity)) .bit
    (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
    ((readWord (tagInTag (ctx := ctx) capacity)).underWorkspace
      (Frame.counterKey ctx (controlWidth capacity)) (.unsignedWord (controlWidth capacity))
      (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh)
    Reference _ (fun value => value.toNat = target) ?_ result positive
  intro middle supported
  exact pushed_read_supported (Frame.counterKey ctx (controlWidth capacity))
    (.unsignedWord (controlWidth capacity))
    (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
    (readWord (tagInTag (ctx := ctx) capacity)) Reference state
    (fun value => value.toNat = target) fixed middle supported

/-- Real cleanup and lexical pops surrounding that selected full quantum child. -/
def selectedCounterExecution (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) (target : Nat)
    {History : Type} [Fintype History]
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History)) :
    State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × (History × (counterScope capacity arms).Path)) :=
  State.popWorkspace (Frame.counterKey ctx (controlWidth capacity))
    (.unsignedWord (controlWidth capacity))
    (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
    (State.popWorkspace (Frame.testKey ctx (controlWidth capacity)) .bit
      (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
      (selectedInnerExecution capacity arms environment Reference target
        (counterState capacity Reference state)))

lemma counterScope_execute_selected (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (target : Nat) (bounded : target ≤ sourceWidth capacity)
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (readWord (tagInTag (ctx := ctx) capacity))).toNat = target) :
    (counterScope capacity arms).execute environment Reference state =
      selectedCounterExecution capacity arms environment Reference target state := by
  rw [counterScope_execute]
  have actual := inner_execute_selected capacity arms environment Reference target bounded
    (counterState capacity Reference state)
    (fun result positive => counterState_tag capacity Reference target state fixed result positive)
  exact congrArg
    (fun output => State.popWorkspace (Frame.counterKey ctx (controlWidth capacity))
      (.unsignedWord (controlWidth capacity))
      (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
      (State.popWorkspace (Frame.testKey ctx (controlWidth capacity)) .bit
        (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh output)) actual

/-- The actual paid Size scope sets the tag from the same supported source input. -/
lemma sizeTag_supported (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (target : Nat)
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (inputInTag capacity input)).toNat.size = target)
    (result : Store (Frame.tagCtx ctx (controlWidth capacity)) ×
      (model.HiddenState × (History × (BitWidth.Size.Scope.code capacity
        (inputInTag capacity input) (tagInTag (ctx := ctx) capacity)).Path)))
    (positive : 0 < (((BitWidth.Size.Scope.code capacity
      (inputInTag capacity input) (tagInTag (ctx := ctx) capacity)).execute
        environment Reference state).block result).mass) :
    (result.1.read (readWord (tagInTag (ctx := ctx) capacity))).toNat = target := by
  rw [BitWidth.Size.Scope.code_record_execute] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let record := BitWidth.Size.Scope.record (model := model) capacity
          (inputInTag capacity input) (tagInTag (ctx := ctx) capacity) entry.1
        (record.1, (entry.2.1, (entry.2.2, record.2)))) result).mp positive
  have stored : (BitWidth.Size.Scope.record (model := model) capacity
      (inputInTag capacity input) (tagInTag (ctx := ctx) capacity) original.1).1 = result.1 :=
    congrArg Prod.fst same
  rw [← stored]
  exact (BitWidth.Size.Scope.record_read capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity) (tag_avoids capacity input) original.1).trans
      (fixed original supported)

omit [BitWord.Selected model] in
/-- A supported original source fiber is unchanged by the actual fresh tag entry. -/
lemma taggedInput_size (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (Reference : Register) {History : Type} [Fintype History]
    (value : Fin (2 ^ sourceWidth capacity))
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toNat = value.val)
    (result : Store (Frame.tagCtx ctx (controlWidth capacity)) × (model.HiddenState × History))
    (positive : 0 < ((state.pushWorkspace (Frame.tagKey ctx)
      (.unsignedWord (controlWidth capacity)) ctx.canonicalFreshKey_fresh).block result).mass) :
    (result.1.read (inputInTag capacity input)).toNat.size = value.val.size := by
  exact pushed_read_supported (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
    ctx.canonicalFreshKey_fresh input Reference state (fun read => read.toNat.size = value.val.size)
    (fun original supported => congrArg Nat.size (fixed original supported)) result positive

/-- The actual complete owning scope selects that original source's fixed quantum child. -/
lemma code_execute_selected (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (value : Fin (2 ^ sourceWidth capacity))
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toNat = value.val) :
    (code capacity input arms).execute environment Reference state =
      let loaded := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
        (tagInTag (ctx := ctx) capacity)).execute environment Reference
          (state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
            ctx.canonicalFreshKey_fresh)
      let clear := Native.leaf (model := model) (allowAllocation := true)
        (clearWordOp (tagInTag (ctx := ctx) capacity))
      State.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh
        ((clear.execute environment Reference
          (selectedCounterExecution capacity arms environment Reference
            value.val.size loaded)).mapHistory (fun history =>
              (history.1, (history.2.1.1.1,
                (history.2.1.1.2, (history.2.1.2, history.2.2)))))) := by
  let pushed := state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
    ctx.canonicalFreshKey_fresh
  let loaded := (BitWidth.Size.Scope.code capacity (inputInTag capacity input)
    (tagInTag (ctx := ctx) capacity)).execute environment Reference pushed
  have inputFixed : ∀ result, 0 < (pushed.block result).mass →
      (result.1.read (inputInTag capacity input)).toNat.size = value.val.size :=
    fun result positive =>
      taggedInput_size capacity input Reference value state fixed result positive
  have tagFixed : ∀ result, 0 < (loaded.block result).mass →
      (result.1.read (readWord (tagInTag (ctx := ctx) capacity))).toNat = value.val.size :=
    fun result positive => sizeTag_supported capacity input environment Reference value.val.size
      pushed inputFixed result positive
  have bounded : value.val.size ≤ sourceWidth capacity := Nat.size_le.mpr value.isLt
  have chosen := counterScope_execute_selected capacity arms environment Reference
    value.val.size bounded loaded tagFixed
  rw [code_execute]
  dsimp only
  rw [chosen]

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
