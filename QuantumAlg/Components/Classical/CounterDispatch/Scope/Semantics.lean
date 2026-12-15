/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Space
import all QuantumAlg.Components.Classical.CounterDispatch.Selected
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Core.Execution.State.Support

/-!
# Actual lexical scope execution and clean native outputs before their pops

The child remains a real arbitrary quantum Circuit. Exact workspace push/pop
and composition equations retain the entire Store, hidden service, Reference,
old History and native/child paths. Clean-control support is derived from the
actual paid final operations, never an independent final-label promise.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

omit [BitWord.Selected model] in
/-- The actual final sequential stage establishes its property at every supported output. -/
lemma supported_sequence {allowAllocation : Bool}
    (environment : model.Environment) (first second : Circuit model ctx ctx allowAllocation)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (property : Store ctx → Prop)
    (all : ∀ entry, 0 < ((second.execute environment Reference
      (first.execute environment Reference state)).block entry).mass → property entry.1)
    (result : Store ctx × (model.HiddenState × (History × (first.seq second).Path)))
    (positive : 0 < (((first.seq second).execute environment Reference state).block result).mass) :
    property result.1 := by
  rw [Circuit.execute_seq] at positive
  exact State.supported_store_mapHistory
    (second.execute environment Reference (first.execute environment Reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    property all result positive

lemma cleanup_supported {width : Nat} (counter : CWriteRef ctx (.unsignedWord width))
    (test : CWriteRef ctx .bit) (different : counter.key ≠ test.key)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (result : Store ctx × (model.HiddenState ×
      (History × (CounterDispatch.cleanup (model := model) counter test).Path)))
    (positive : 0 < (((CounterDispatch.cleanup (model := model) counter test).execute
      environment Reference state).block result).mass) :
    result.1.read (readWord counter) = CShape.wordOfNat width 0 ∧
      (result.1.read (readBit test)).toBool = false := by
  rw [CounterDispatch.cleanup_execute] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let record := cleanupStep (model := model) counter test entry.1
        (record.1, (entry.2.1, (entry.2.2, record.2)))) result).mp positive
  have stored : (cleanupStep (model := model) counter test original.1).1 = result.1 :=
    congrArg Prod.fst same
  exact stored ▸ ⟨cleanup_counter counter test original.1,
    cleanup_test counter test different original.1⟩

/-- Every actual quantum child is followed by the same genuine two-cell native cleanup. -/
lemma counter_code_supported {width : Nat} (limit : Nat)
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (different : counter.key ≠ test.key)
    (arms : Fin (limit + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (result : Store ctx × (model.HiddenState ×
      (History × (CounterDispatch.code limit tag counter test arms).Path)))
    (positive : 0 < (((CounterDispatch.code limit tag counter test arms).execute
      environment Reference state).block result).mass) :
    result.1.read (readWord counter) = CShape.wordOfNat width 0 ∧
      (result.1.read (readBit test)).toBool = false := by
  unfold CounterDispatch.code at positive
  apply supported_sequence environment (initialization counter test)
    ((chain tag counter test (List.ofFn arms)).seq (CounterDispatch.cleanup counter test))
    Reference state (fun store =>
      store.read (readWord counter) = CShape.wordOfNat width 0 ∧
        (store.read (readBit test)).toBool = false) ?_ result positive
  intro middle supported
  apply supported_sequence environment (chain tag counter test (List.ofFn arms))
    (CounterDispatch.cleanup counter test) Reference
    ((initialization (model := model) counter test).execute environment Reference state)
    (fun store => store.read (readWord counter) = CShape.wordOfNat width 0 ∧
      (store.read (readBit test)).toBool = false) ?_ middle supported
  intro final supported
  exact cleanup_supported counter test different environment Reference _ final supported

/-- The two real workspace pops occur after the actual fixed child's complete quantum execution. -/
lemma counterScope_execute (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Frame.tagCtx ctx (controlWidth capacity)) Reference
      (model.HiddenState × History)) :
    (counterScope capacity arms).execute environment Reference state =
      State.popWorkspace (Frame.counterKey ctx (controlWidth capacity))
        (.unsignedWord (controlWidth capacity))
        (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
        (State.popWorkspace (Frame.testKey ctx (controlWidth capacity)) .bit
          (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
          ((inner capacity arms).execute environment Reference
            ((state.pushWorkspace (Frame.counterKey ctx (controlWidth capacity))
              (.unsignedWord (controlWidth capacity))
              (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh).pushWorkspace
                (Frame.testKey ctx (controlWidth capacity)) .bit
                (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh))) := by
  unfold counterScope
  rw [Circuit.execute_workspace, Circuit.execute_workspace, Circuit.execute_identity_embed]

/-- Full three-stage CQ execution with actual tag allocation/pop and all original histories. -/
lemma code_execute (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (code capacity input arms).execute environment Reference state =
      let load := BitWidth.Size.Scope.code capacity (inputInTag capacity input)
        (tagInTag (ctx := ctx) capacity)
      let choose := counterScope capacity arms
      let clear := Native.leaf (model := model) (allowAllocation := true)
        (clearWordOp (tagInTag (ctx := ctx) capacity))
      State.popWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
        ctx.canonicalFreshKey_fresh
        ((clear.execute environment Reference
          (choose.execute environment Reference
            (load.execute environment Reference
              (state.pushWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
                ctx.canonicalFreshKey_fresh)))).mapHistory (fun history =>
                  (history.1, (history.2.1.1.1,
                    (history.2.1.1.2, (history.2.1.2, history.2.2)))))) := by
  unfold code
  rw [Circuit.execute_workspace, Circuit.execute_seq, Circuit.execute_seq, State.mapHistory_comp]
  rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
