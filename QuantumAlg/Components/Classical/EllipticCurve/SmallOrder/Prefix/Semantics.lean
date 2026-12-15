/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Store
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Complete records of the actual paid small-order prefix

The interpreter selects its real Boolean arm using the stored order. Small
valid inputs return a fitted discrete logarithm, while a rejected cutoff leaves
the actual allocated optional result absent. Every equation retains the whole
returned store, hidden state, previous history, selected path and reference.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

attribute [local implicit_reducible] outputShape resultCtx post

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

private def scanRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Store (post ctx capacity) × model.HiddenState →
      (Store (post ctx capacity) × model.HiddenState) ×
        (Scan.Input.into (model := model)
          (liftInput capacity input) (resultRef ctx capacity)).Path :=
  Classical.choose (Scan.Input.into_solutionRecord (model := model) (environment := environment)
    witness (liftInput capacity input) (resultRef ctx capacity)
      (Nat.le_add_right capacity 4))

/-- The actual decision record is followed by the actual fixed arm and its complete path. -/
def bodyRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Store (post ctx capacity) × model.HiddenState →
      (Store (post ctx capacity) × model.HiddenState) ×
        (body (model := model) (liftInput capacity input)
          (flagRef ctx capacity) (resultRef ctx capacity)).Path :=
  let supplied := liftInput capacity input
  let flag := flagRef ctx capacity
  let output := resultRef ctx capacity
  let scan := Scan.Input.into (model := model) supplied output
  let idle := Circuit.id (model := model) (post ctx capacity)
  let first := Circuit.preserveHiddenRecord
    (Cutoff.step (environment := environment) (EllipticCurve.Input.orderRef supplied) flag)
  let second := fun before => Circuit.conditionalClassicalStep scan idle
    (scanRecord (environment := environment) witness input) (fun entry => (entry, ()))
      (before.1.read (Cutoff.flagRead flag)).toBool before
  Circuit.sequenceRecord (Cutoff.into (EllipticCurve.Input.orderRef supplied) flag)
    (selected supplied flag output) first second

/-- The paid decision and selected scan preserve the complete actual execution record. -/
lemma body_execute (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (post ctx capacity) Reference (model.HiddenState × History)) :
    (body (model := model) (liftInput capacity input)
      (flagRef ctx capacity) (resultRef ctx capacity)).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := bodyRecord (environment := environment) witness input (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history historyFinite initial
    exact Cutoff.into_execute _ _ reference initial
  · intro reference history historyFinite initial
    refine (Circuit.execute_ifBit_mapClassical environment
      (Cutoff.flagRead (flagRef ctx capacity))
      (Scan.Input.into (model := model) (liftInput capacity input) (resultRef ctx capacity))
      (.id (post ctx capacity)) (scanRecord (environment := environment) witness input)
      (fun entry => (entry, ())) ?_ ?_ reference initial).trans ?_
    · exact (Classical.choose_spec
        (Scan.Input.into_solutionRecord (model := model) (environment := environment)
          witness (liftInput capacity input) (resultRef ctx capacity)
            (Nat.le_add_right capacity 4))).1
    · intro reference history historyFinite initial
      exact (Circuit.execute_id_mapClassical (environment := environment)
        reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- On an accepted valid order, the complete store contains the actual first matched scalar. -/
lemma bodyRecord_small (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store (post ctx capacity) × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness
      (before.1.read (liftInput capacity input)))
    (small : (before.1.read
      (EllipticCurve.Input.orderRef (liftInput capacity input))).toNat ≤ scanBound capacity) :
    ∃ scalar < (before.1.read
        (EllipticCurve.Input.orderRef (liftInput capacity input))).toNat,
      (CShape.wordOfNat (capacity + 4) scalar).toNat = scalar ∧
      scalar • witness.instanceData.basePoint.toMathlib =
        witness.instanceData.targetPoint.toMathlib ∧
      (bodyRecord (environment := environment) witness input before).1.1 =
        (before.1.write (flagRef ctx capacity) (.bit true)).write
          (resultRef ctx capacity) (.optionSome (CShape.wordOfNat (capacity + 4) scalar)) := by
  let supplied := liftInput capacity input
  let flag := flagRef ctx capacity
  let output := resultRef ctx capacity
  let after := (Cutoff.step (environment := environment)
    (EllipticCurve.Input.orderRef supplied) flag before.1).1
  have afterEq : after = before.1.write flag (.bit true) := by
    dsimp only [after]
    rw [Cutoff.step_store]
    simp only [supplied, small, decide_true]
  have inputEq : after.read supplied = before.1.read supplied := by
    rw [afterEq]
    exact write_flag_read input before.1 (.bit true)
  have orderEq : after.read (EllipticCurve.Input.orderRef supplied) =
      before.1.read (EllipticCurve.Input.orderRef supplied) := by
    rw [EllipticCurve.Input.read_orderRef, EllipticCurve.Input.read_orderRef, inputEq]
  have choice : (after.read (Cutoff.flagRead flag)).toBool = true := by
    rw [afterEq]
    exact congrArg CShape.Value.toBool (Store.read_write_same before.1 flag _)
  obtain ⟨scalar, bounded, fitted, solution, storeEq⟩ :=
    (Classical.choose_spec
      (Scan.Input.into_solutionRecord (model := model) (environment := environment)
        witness supplied output (Nat.le_add_right capacity 4))).2
      (after, before.2) (by rw [inputEq]; exact validInput) (by rw [orderEq]; exact small)
  refine ⟨scalar, ?_, fitted, solution, ?_⟩
  · simpa only [orderEq] using bounded
  · have actual : (bodyRecord (environment := environment) witness input before).1.1 =
        (scanRecord (environment := environment) witness input (after, before.2)).1.1 := by
      unfold bodyRecord Circuit.sequenceRecord Circuit.preserveHiddenRecord
      change (Circuit.conditionalClassicalStep _ _ _ _
        (after.read (Cutoff.flagRead flag)).toBool (after, before.2)).1.1 = _
      rw [choice]
      rfl
    exact actual.trans (storeEq.trans (congrArg (fun store => store.write output
      (.optionSome (CShape.wordOfNat (capacity + 4) scalar))) afterEq))

/-- A rejected cutoff executes identity and changes only the actual decision bit. -/
lemma bodyRecord_large (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store (post ctx capacity) × model.HiddenState)
    (large : ¬ (before.1.read
      (EllipticCurve.Input.orderRef (liftInput capacity input))).toNat ≤ scanBound capacity) :
    (bodyRecord (environment := environment) witness input before).1.1 =
      before.1.write (flagRef ctx capacity) (.bit false) := by
  let supplied := liftInput capacity input
  let flag := flagRef ctx capacity
  let after := (Cutoff.step (environment := environment)
    (EllipticCurve.Input.orderRef supplied) flag before.1).1
  have afterEq : after = before.1.write flag (.bit false) := by
    dsimp only [after]
    rw [Cutoff.step_store]
    simp only [supplied, large, decide_false]
  have choice : (after.read (Cutoff.flagRead flag)).toBool = false := by
    rw [afterEq]
    exact congrArg CShape.Value.toBool (Store.read_write_same before.1 flag _)
  change (Circuit.conditionalClassicalStep _ _ _ _
    (after.read (Cutoff.flagRead flag)).toBool (after, before.2)).1.1 = _
  rw [choice]
  exact afterEq

/-- Both actual retained paths precede the complete decision-and-scan record. -/
def record (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState) :
    (Store (post ctx capacity) × model.HiddenState) × (code (model := model) input).Path :=
  let result := bodyRecord (environment := environment) witness input
    (preparedStore capacity before.1, before.2)
  (result.1, (((), ()), result.2))

/-- The closed prefix retains every complete reference block and prior history. -/
lemma code_execute (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) input).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := record (environment := environment) witness input (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  unfold code
  rw [Circuit.execute_seq, body_execute witness input]
  dsimp only [allocate, resultCtx, post]
  rw [Circuit.execute_seq, Circuit.execute_retain, Circuit.execute_retain]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod ctx.register Reference) (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr
    (D := Store (post ctx capacity) ×
      (model.HiddenState × (History × (code (model := model) input).Path))) state rfl

omit [BitWord.Selected model] in
private lemma prepared_order (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx) :
    (preparedStore capacity before).read
        (EllipticCurve.Input.orderRef (liftInput capacity input)) =
      before.read (EllipticCurve.Input.orderRef input) := by
  rw [EllipticCurve.Input.read_orderRef, preparedStore_read, EllipticCurve.Input.read_orderRef]

/-- The actual small-order output is fitted, correct, and stored after the paid true decision. -/
lemma record_small (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness (before.1.read input))
    (small : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity) :
    ∃ scalar < (before.1.read (EllipticCurve.Input.orderRef input)).toNat,
      (CShape.wordOfNat (capacity + 4) scalar).toNat = scalar ∧
      scalar • witness.instanceData.basePoint.toMathlib =
        witness.instanceData.targetPoint.toMathlib ∧
      (record (environment := environment) witness input before).1.1 =
        ((preparedStore capacity before.1).write (flagRef ctx capacity) (.bit true)).write
          (resultRef ctx capacity) (.optionSome (CShape.wordOfNat (capacity + 4) scalar)) := by
  have bounded : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ 2 ^ capacity := by
    rw [EllipticCurve.Input.read_orderRef]
    exact EllipticCurve.Input.valid_order_le_capacity witness validInput
  have accepted := (order_le_scanBound_iff capacity _ bounded).mpr small
  have result := bodyRecord_small (environment := environment) witness input
    (preparedStore capacity before.1, before.2)
    (by rw [preparedStore_read]; exact validInput)
    (by rw [prepared_order]; exact accepted)
  simpa only [record, prepared_order] using result

/-- A rejected order leaves the full returned store and absent result explicitly available. -/
lemma record_large (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState)
    (large : ¬ (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity) :
    (record (environment := environment) witness input before).1.1 =
        (preparedStore capacity before.1).write (flagRef ctx capacity) (.bit false) ∧
      (record (environment := environment) witness input before).1.1.read
        (.storage (resultRef ctx capacity).toCStorageRef) = .optionNone ∧
      (record (environment := environment) witness input before).1.1.read
        (Cutoff.flagRead (flagRef ctx capacity)) = .bit false := by
  have rejected :
      ¬ (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ scanBound capacity :=
    fun small => large (small.trans (Nat.min_le_left _ _))
  have storeEq := bodyRecord_large (environment := environment) witness input
    (preparedStore capacity before.1, before.2) (by rw [prepared_order]; exact rejected)
  have actual : (record (environment := environment) witness input before).1.1 =
      (preparedStore capacity before.1).write (flagRef ctx capacity) (.bit false) := storeEq
  refine ⟨actual, ?_, ?_⟩
  · exact (congrArg (fun store => store.read
      (.storage (resultRef ctx capacity).toCStorageRef)) actual).trans
      ((write_flag_result (preparedStore capacity before.1) (.bit false)).trans
        (preparedStore_result before.1))
  · exact (congrArg (fun store => store.read (Cutoff.flagRead (flagRef ctx capacity)))
      actual).trans (Store.read_write_same _ (flagRef ctx capacity) (.bit false))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
