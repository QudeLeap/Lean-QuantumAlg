/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-! # A deterministic child of the actual paid prefix retains the complete chronological path -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {countWidth : Nat} (reads : RetryReads ctx countWidth) (slot : Nat)

private def comparisonServiceRecord :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (selectSlot (model := model) reads slot).Path :=
  Circuit.preserveHiddenRecord (selectSlotRecord (model := model) reads slot)

variable (child : Circuit model ctx ctx)
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × child.Path)

private def selectChild : Circuit model ctx ctx :=
  .ifBit (activeInput reads) child (.id ctx)

private def selectChildRecord (input : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) × (selectChild reads child).Path :=
  Circuit.conditionalClassicalStep child (.id ctx) record (fun input => (input, ()))
    (input.1.read (activeInput reads)).toBool input

/-- The stored comparison and selected branch are the exact real deterministic transition. -/
def selectedSlotRecord :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (selectedSlot reads slot child).Path :=
  Circuit.sequenceRecord (selectSlot (model := model) reads slot) (selectChild reads child)
    (comparisonServiceRecord reads slot) (selectChildRecord reads child record)

variable (environment : model.Environment)
    (executed : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      child.execute environment Reference state =
        state.mapClassical (fun row =>
          let after := record (row.1, row.2.1)
          (after.1.1, (after.1.2, (row.2.2, after.2)))))

omit [BitWord.Selected model] in
include executed in
private lemma selectChild_executes (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectChild reads child).execute environment Reference state =
      state.mapClassical (fun row =>
        let after := selectChildRecord reads child record (row.1, row.2.1)
        (after.1.1, (after.1.2, (row.2.2, after.2)))) := by
  unfold selectChild
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  refine (Circuit.execute_ifBit_mapClassical environment (activeInput reads) child idle record
    (fun input => (input, ())) ?_ ?_ Reference state).trans ?_
  · intro Ref H _ before
    exact (executed Ref before).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro Ref H _ before
    unfold idle
    rw [Circuit.execute_id_mapClassical]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

include executed in
/-- A deterministic child, including recovery, runs in the actual native selector. -/
lemma selectedSlot_executes_record (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectedSlot reads slot child).execute environment Reference state =
      state.mapClassical (fun row =>
        let after := selectedSlotRecord reads slot child record (row.1, row.2.1)
        (after.1.1, (after.1.2, (row.2.2, after.2)))) := by
  exact Circuit.execute_sequenceRecord (selectSlot (model := model) reads slot)
    (selectChild reads child) environment (comparisonServiceRecord reads slot)
    (selectChildRecord reads child record)
    (fun Ref {_} _ initial =>
      (selectSlot_actual reads slot environment Ref initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    (selectChild_executes reads child record environment executed) Reference state

/-- The real Store-dependent bit selects the exact active or idle Store/service update. -/
lemma selectedSlotRecord_store (fits : slot < 2 ^ countWidth)
    (before : Store ctx × model.HiddenState) :
    let checked := ((selectSlotRecord (model := model) reads slot before.1).1, before.2)
    (selectedSlotRecord reads slot child record before).1 =
      if slot < (before.1.read reads.count).toNat then (record checked).1 else checked := by
  let compared := (selectSlotRecord (model := model) reads slot before.1).1
  have flag := congrArg CShape.Value.toBool (selectSlotRecord_active (model := model) reads
    slot before.1 fits)
  change (selectChildRecord reads child record (compared, before.2)).1 = _
  unfold selectChildRecord
  change (compared.read (activeInput reads)).toBool =
    decide (slot < (before.1.read reads.count).toNat) at flag
  rw [flag]
  by_cases chosen : slot < (before.1.read reads.count).toNat
  · simp only [chosen, ite_true, decide_true, Circuit.conditionalClassicalStep, compared]
  · simp only [chosen, ite_false, decide_false, Circuit.conditionalClassicalStep, compared]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
