/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Selected
import all QuantumAlg.Components.Classical.CounterDispatch.Record
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Support
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Full actual selected execution with its existing native path record

The real finite selection recursion retains every compare and increment path.
A unitary contract is consumed only for the reached existing child. The output
record uses the existing `selectRecord` and its real path injection; there is
no alternative Circuit, selected-State recursion or record implementation.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution


variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- The actual selected native chain applies the selected child's unitary and keeps its real path.
Only the reached fixed child needs the stated semantic contract. The result uses the existing
`selectRecord`, including its actual comparison paths and path injection. -/
lemma selectedExecution_unitary_record
    (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (environment : model.Environment)
    (Reference : Register) (target : Nat) (fits : target < 2 ^ width)
    (property : Store ctx → Prop)
    (comparePreserves : ∀ store, property store →
      property (store.applyOp (compareOp tag counter test)))
    (incrementPreserves : ∀ store, property store → property (store.applyOp (incrementOp counter)))
    (operator : UnitaryOperator (Register.prod ctx.register Reference))
    (arms : List (Circuit model ctx ctx false)) :
    ∀ (records : (index : Fin arms.length) → Store ctx → Store ctx × (arms.get index).Path)
      (start : Nat)
      (_children : ∀ (index : Fin arms.length), start + index.val = target →
        ∀ {ChildHistory : Type} [Fintype ChildHistory]
          (incoming : State ctx Reference (model.HiddenState × ChildHistory)),
          (∀ entry, 0 < (incoming.block entry).mass → property entry.1) →
          (arms.get index).execute environment Reference incoming =
            (incoming.applyUnitary fun _ => operator).mapClassical (fun entry =>
              let actual := records index entry.1
              (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
      {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      counterFixed (model := model) tag counter target start state →
      (∀ entry, 0 < (state.block entry).mass → property entry.1) →
      start ≤ target → target - start < arms.length →
      selectedExecution tag counter test environment Reference target arms start state =
        (state.applyUnitary fun _ => operator).mapClassical (fun entry =>
          match selectRecord (model := model) tag counter test arms entry.1 with
          | .missing after path => (after, (entry.2.1, (entry.2.2, path)))
          | .hit index before inject =>
              let actual := records index before
              (actual.1, (entry.2.1, (entry.2.2, inject actual.2)))) := by
  induction arms with
  | nil =>
      intro records start children history finite state fixed supported before present
      simp only [List.length_nil] at present
      omega
  | cons arm rest ih =>
      intro records start children history finite state fixed supported before present
      let comparison := Native.leaf (model := model) (allowAllocation := false)
        (compareOp tag counter test)
      let increase := Native.leaf (model := model) (allowAllocation := false)
        (incrementOp counter)
      let compared := comparison.execute environment Reference state
      have comparedSupported : ∀ entry, 0 < (compared.block entry).mass → property entry.1 := by
        exact native_supported (compareOp tag counter test) environment Reference state property
          (fun entry positive => comparePreserves entry.1 (supported entry positive))
      have comparedFixed : counterFixed (model := model) tag counter target start compared := by
        intro entry positive
        have values := compare_supported tag counter test separate environment Reference
          target start state fixed entry positive
        exact ⟨values.1, values.2.1⟩
      by_cases hit : target = start
      · have child := children ⟨0, by simp⟩
          (by change start + 0 = target; exact (Nat.add_zero start).trans hit.symm)
          compared comparedSupported
        have lifted := congrArg
          (fun current : State ctx Reference
              (model.HiddenState × ((history × comparison.Path) × arm.Path)) =>
            (current.mapHistory (fun record =>
              (record.1, (record.2.1.1, (record.2.1.2, Sum.inl record.2.2)))) :
              State ctx Reference
                (model.HiddenState × (history × (chain tag counter test (arm :: rest)).Path))))
          child
        rw [selectedExecution, ite_eq_left hit]
        refine lifted.trans ?_
        dsimp only [compared, comparison]
        simp only [Native.leaf_execute, State.mapHistory,
          ExecutionState.applyUnitary_mapClassical,
          ExecutionState.executionState_mapClassical_comp, Function.comp_def]
        refine (ExecutionState.executionState_mapClassical_congr _ rfl).trans
          ((ExecutionState.mapClassical_congr_on_positive _ _ _ ?_).trans
            (ExecutionState.executionState_mapClassical_congr _ rfl))
        intro entry positive
        have supportedEntry : 0 < (state.block entry).mass := by
          simpa only [ExecutionState.applyUnitary_block_mass] using positive
        obtain ⟨tagValue, counterValue⟩ := fixed entry supportedEntry
        have flagValue : ((Native.step (model := model) (allowAllocation := false)
            (compareOp tag counter test) entry.1).1.read (readBit test)).toBool =
              decide (target = start) := by
          simpa only [Native.step, BitWord.instructionStep, tagValue, counterValue]
            using compare_read tag counter test entry.1
        have flag := flagValue.trans (decide_eq_true hit)
        simp only [selectRecord, flag, ite_true]
      · let increased := increase.execute environment Reference compared
        have increasedSupported : ∀ entry, 0 < (increased.block entry).mass →
            property entry.1 := by
          exact native_supported (incrementOp counter) environment Reference compared property
            (fun entry positive => incrementPreserves entry.1 (comparedSupported entry positive))
        have increasedFixed : counterFixed (model := model) tag counter target (start + 1)
            increased := by
          intro entry positive
          exact increment_supported tag counter test separate environment Reference target start
            (by omega) compared comparedFixed entry positive
        have remaining : target - (start + 1) < rest.length := by
          simp only [List.length_cons] at present
          omega
        have tailChildren : ∀ (index : Fin rest.length), start + 1 + index.val = target →
            ∀ {ChildHistory : Type} [Fintype ChildHistory]
              (incoming : State ctx Reference (model.HiddenState × ChildHistory)),
              (∀ entry, 0 < (incoming.block entry).mass → property entry.1) →
              (rest.get index).execute environment Reference incoming =
                (incoming.applyUnitary fun _ => operator).mapClassical (fun entry =>
                  let actual := records index.succ entry.1
                  (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
          intro index selected childHistory childFinite incoming allowed
          exact children index.succ (by simp only [Fin.val_succ]; omega)
            incoming allowed
        have following := ih (fun index => records index.succ) (start + 1) tailChildren
          increased increasedFixed increasedSupported (by omega) remaining
        have lifted := congrArg
          (fun current : State ctx Reference
              (model.HiddenState ×
                (((history × comparison.Path) × increase.Path) ×
                  (chain tag counter test rest).Path)) =>
            (current.mapHistory (fun record =>
              (record.1, (record.2.1.1.1,
                (record.2.1.1.2, Sum.inr (record.2.1.2, record.2.2))))) :
              State ctx Reference
                (model.HiddenState × (history × (chain tag counter test (arm :: rest)).Path))))
          following
        rw [selectedExecution, ite_eq_right hit]
        refine lifted.trans ?_
        dsimp only [increased, increase, compared, comparison]
        simp only [Native.leaf_execute, State.mapHistory,
          ExecutionState.applyUnitary_mapClassical,
          ExecutionState.executionState_mapClassical_comp, Function.comp_def]
        refine (ExecutionState.executionState_mapClassical_congr _ rfl).trans
          ((ExecutionState.mapClassical_congr_on_positive _ _ _ ?_).trans
            (ExecutionState.executionState_mapClassical_congr _ rfl))
        intro entry positive
        have supportedEntry : 0 < (state.block entry).mass := by
          simpa only [ExecutionState.applyUnitary_block_mass] using positive
        obtain ⟨tagValue, counterValue⟩ := fixed entry supportedEntry
        have flagValue : ((Native.step (model := model) (allowAllocation := false)
            (compareOp tag counter test) entry.1).1.read (readBit test)).toBool =
              decide (target = start) := by
          simpa only [Native.step, BitWord.instructionStep, tagValue, counterValue]
            using compare_read tag counter test entry.1
        have flag := flagValue.trans (decide_eq_false hit)
        simp only [selectRecord, flag, Bool.false_eq_true, ite_false]
        cases selectRecord (model := model) tag counter test rest
          (Native.step (model := model) (allowAllocation := false) (incrementOp counter)
            (Native.step (model := model) (allowAllocation := false)
              (compareOp tag counter test) entry.1).1).1 <;> rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
