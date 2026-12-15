/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Conditional
import all QuantumAlg.Components.Classical.CounterDispatch.Endpoint
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Complete actual quantum children under a fixed supported counter fiber

`selectedExecution` is a mathematical description of the same native prefix
and the supplied fixed child's genuine quantum execution. It is not an entry
Circuit, a runtime program builder, a classical evaluation of the child, or
an independent resource implementation. Resource bounds remain attached to
the original fixed `chain` and its real native/conditional syntax.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- A complete supported input fiber fixes the actual tag and current candidate. -/
def counterFixed (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (target start : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) : Prop :=
  ∀ entry, 0 < (state.block entry).mass →
    (entry.1.read tag).toNat = target ∧ (entry.1.read (readWord counter)).toNat = start

/-- Execute the real native prefix and one existing quantum child, retaining every native path. -/
def selectedExecution (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (environment : model.Environment) (Reference : Register) (target : Nat) :
    (arms : List (Circuit model ctx ctx false)) → (start : Nat) →
    {History : Type} → [Fintype History] →
    State ctx Reference (model.HiddenState × History) →
      State ctx Reference (model.HiddenState × (History × (chain tag counter test arms).Path))
  | [], _, _, _, state =>
      (Circuit.id (model := model) (allowAllocation := false) ctx).execute
        environment Reference state
  | arm :: rest, start, _, _, state =>
      let compared := (Native.leaf (model := model) (allowAllocation := false)
        (compareOp tag counter test)).execute environment Reference state
      if target = start then
        (arm.execute environment Reference compared).mapHistory (fun record =>
          (record.1, (record.2.1.1, (record.2.1.2, Sum.inl record.2.2))))
      else
        let increased := (Native.leaf (model := model) (allowAllocation := false)
          (incrementOp counter)).execute environment Reference compared
        let following := selectedExecution tag counter test environment Reference target
          rest (start + 1) increased
        following.mapHistory (fun record =>
          (record.1, (record.2.1.1.1,
            (record.2.1.1.2, Sum.inr (record.2.1.2, record.2.2)))))

/-- Positive native output blocks arise from the actual complete deterministic input records. -/
lemma native_supported {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (property : Store ctx → Prop)
    (all : ∀ entry, 0 < (state.block entry).mass → property (entry.1.applyOp op))
    (result : Store ctx × (model.HiddenState ×
      (History × (Native.leaf (model := model) (allowAllocation := false) op).Path)))
    (positive : 0 < (((Native.leaf (model := model) (allowAllocation := false) op).execute
      environment Reference state).block result).mass) : property result.1 := by
  rw [Native.leaf_execute] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let record := Native.step (model := model) (allowAllocation := false) op entry.1
        (record.1, (entry.2.1, (entry.2.2, record.2)))) result).mp positive
  have stored : original.1.applyOp op = result.1 := congrArg Prod.fst same
  exact stored ▸ all original supported

lemma compare_supported (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History] (target start : Nat)
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : counterFixed (model := model) tag counter target start state)
    (result : Store ctx × (model.HiddenState ×
      (History × (Native.leaf (model := model) (allowAllocation := false)
        (compareOp tag counter test)).Path)))
    (positive : 0 < (((Native.leaf (model := model) (allowAllocation := false)
      (compareOp tag counter test)).execute environment Reference state).block result).mass) :
    (result.1.read tag).toNat = target ∧
      (result.1.read (readWord counter)).toNat = start ∧
        (result.1.read (readBit test)).toBool = decide (target = start) := by
  apply native_supported (compareOp tag counter test) environment Reference state
    (fun store => (store.read tag).toNat = target ∧
      (store.read (readWord counter)).toNat = start ∧
        (store.read (readBit test)).toBool = decide (target = start)) ?_ result positive
  intro entry supported
  obtain ⟨tagValue, counterValue⟩ := fixed entry supported
  rw [compare_tag tag counter test separate, compare_counter tag counter test separate,
    compare_read, tagValue, counterValue]
  exact ⟨rfl, rfl, rfl⟩

lemma increment_supported (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History] (target start : Nat)
    (fits : start + 1 < 2 ^ width) (state : State ctx Reference (model.HiddenState × History))
    (fixed : counterFixed (model := model) tag counter target start state)
    (result : Store ctx × (model.HiddenState ×
      (History × (Native.leaf (model := model) (allowAllocation := false)
        (incrementOp counter)).Path)))
    (positive : 0 < (((Native.leaf (model := model) (allowAllocation := false)
      (incrementOp counter)).execute environment Reference state).block result).mass) :
    (result.1.read tag).toNat = target ∧
      (result.1.read (readWord counter)).toNat = start + 1 := by
  apply native_supported (incrementOp counter) environment Reference state
    (fun store => (store.read tag).toNat = target ∧
      (store.read (readWord counter)).toNat = start + 1) ?_ result positive
  intro entry supported
  obtain ⟨tagValue, counterValue⟩ := fixed entry supported
  rw [increment_tag tag counter test separate, increment_read, counterValue,
    Nat.mod_eq_of_lt fits]
  exact ⟨tagValue, rfl⟩

/-- The complete actual chain executes the selected quantum child on its genuine native prefix. -/
lemma chain_execute_selected (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (environment : model.Environment)
    (Reference : Register) (target : Nat) (fits : target < 2 ^ width)
    (arms : List (Circuit model ctx ctx false)) :
    ∀ (start : Nat) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      counterFixed (model := model) tag counter target start state → start ≤ target →
      target - start < arms.length →
      (chain tag counter test arms).execute environment Reference state =
        selectedExecution tag counter test environment Reference target arms start state := by
  induction arms with
  | nil =>
      intro start history _ state fixed before present
      simp only [List.length_nil] at present
      omega
  | cons arm rest ih =>
      intro start history _ state fixed before present
      let comparison := Native.leaf (model := model) (allowAllocation := false)
        (compareOp tag counter test)
      let increase := Native.leaf (model := model) (allowAllocation := false) (incrementOp counter)
      let compared := comparison.execute environment Reference state
      have nextFixed : counterFixed (model := model) tag counter target start compared := by
        intro result positive
        have actual := compare_supported tag counter test separate environment Reference
          target start state fixed result positive
        exact ⟨actual.1, actual.2.1⟩
      have flag : ∀ result, 0 < (compared.block result).mass →
          (result.1.read (readBit test)).toBool = decide (target = start) := by
        intro result positive
        exact (compare_supported tag counter test separate environment Reference
          target start state fixed result positive).2.2
      by_cases same : target = start
      · have selected : ∀ result, 0 < (compared.block result).mass →
            (result.1.read (readBit test)).toBool = true := by
          intro result positive
          rw [flag result positive, same]
          exact decide_eq_true rfl
        have branch := conditional_execute_fixed (readBit test) arm
          (increase.seq (chain tag counter test rest)) environment Reference true compared selected
        change (comparison.seq (.ifBit (readBit test) arm
          (increase.seq (chain tag counter test rest)))).execute environment Reference state = _
        rw [Circuit.execute_seq, branch, State.mapHistory_comp]
        rw [selectedExecution, ite_eq_left same]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
      · have strict : start < target := by omega
        let increased := increase.execute environment Reference compared
        have afterFixed : counterFixed (model := model) tag counter target (start + 1)
            increased := by
          intro result positive
          exact increment_supported tag counter test separate environment Reference target start
            (by omega) compared nextFixed result positive
        have remaining : target - (start + 1) < rest.length := by
          simp only [List.length_cons] at present
          omega
        have actualRest := ih (start + 1) increased afterFixed (by omega) remaining
        have selected : ∀ result, 0 < (compared.block result).mass →
            (result.1.read (readBit test)).toBool = false := by
          intro result positive
          rw [flag result positive]
          exact decide_eq_false same
        have branch := conditional_execute_fixed (readBit test) arm
          (increase.seq (chain tag counter test rest)) environment Reference false compared selected
        change (comparison.seq (.ifBit (readBit test) arm
          (increase.seq (chain tag counter test rest)))).execute environment Reference state = _
        rw [Circuit.execute_seq, branch, Circuit.execute_seq, actualRest,
          State.mapHistory_comp, State.mapHistory_comp]
        rw [selectedExecution, ite_eq_right same]
        exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
