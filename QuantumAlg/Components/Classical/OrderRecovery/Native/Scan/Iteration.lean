/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan.Placement
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Actual activity-gated finite recovery scan

Each finite slot reads the current stored active bit. Inactive slots execute
identity, with no division, validation or padded events. Active slots execute
the real lexical candidate visit and update that same active latch. Ordinary
iteration of the already-proved concrete store update describes the sole
interpreter's output; it is not an extra execution parameter.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native

open Execution ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- Only the actual true activity branch invokes a lexical candidate visit. -/
def activityChoice (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (value : CShape.Value .bit) : Circuit model ctx ctx :=
  if value.toBool then activeVisit (model := model) spec base cells else .id ctx

/-- The concrete selected activity update and its actual branch path. -/
def activityChoiceStep (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (value : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (activityChoice (model := model) spec base cells value).Path :=
  match value with
  | .bit false => (store, ())
  | .bit true => activeVisitStep (model := model) spec base cells store

/-- Every actual finite slot first reads the current stored activity latch. -/
def scanSlot (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) : Circuit model ctx ctx :=
  .ifBit (cellRead cells.cursor.active) (activeVisit (model := model) spec base cells) (.id ctx)

/-- Keep the actual chosen child's complete path in the fixed activity test. -/
private def scanSlotPath (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (value : CShape.Value .bit)
    (path : (activityChoice (model := model) spec base cells value).Path) :
    (scanSlot (model := model) spec base cells).Path := by
  cases value with
  | bit value =>
      cases value
      · exact Sum.inr path
      · exact Sum.inl path

/-- Concrete slot record, including the activity value read from its real incoming store. -/
def scanSlotStep (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx) :
    Store ctx × (scanSlot (model := model) spec base cells).Path :=
  let value := store.read (cellRead cells.cursor.active)
  let selected := activityChoiceStep (model := model) spec base cells value store
  (selected.1, scanSlotPath spec base cells value selected.2)

/-- The actual slot executes precisely the branch selected by its real activity read. -/
lemma nativeScan_slot_execute (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (scanSlot (model := model) spec base cells).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((scanSlotStep (model := model) spec base cells entry.1).1,
          (entry.2.1, (entry.2.2,
            (scanSlotStep (model := model) spec base cells entry.1).2)))) := by
  refine (Circuit.execute_ifBitStoreRecord (cellRead cells.cursor.active)
    (activeVisit (model := model) spec base cells) (.id ctx) environment
    (activeVisitStep (model := model) spec base cells) (fun current => (current, ()))
    (fun reference {_} _ current => nativeScan_activeVisit_execute spec base cells
      reference current)
    (fun reference {_} _ current => by
      have idle := Circuit.execute_id_mapClassical (environment := environment)
        (allowAllocation := true) reference current
      exact idle.trans (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only [scanSlotStep, Circuit.ifBitStoreRecord]
  generalize entry.1.read (cellRead cells.cursor.active) = value
  cases value with
  | bit value => cases value <;> rfl

/-- The complete finite scan uses the existing circuit iteration constructor. -/
def scan (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (fuel : Nat) : Circuit model ctx ctx :=
  .iterate fuel (scanSlot (model := model) spec base cells)

/-- The only interpreter's final store and every actual finite slot path are correlated. -/
lemma nativeScan_execute (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (fuel : Nat)
    {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (scan (model := model) spec base cells fuel).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((fun store => (scanSlotStep (model := model) spec base cells store).1)^[fuel] entry.1,
          (entry.2.1, (entry.2.2, fun index : Fin fuel =>
            (scanSlotStep (model := model) spec base cells
              ((fun store => (scanSlotStep (model := model) spec base cells store).1)^[index.val]
                entry.1)).2)))) := by
  let jointStep := fun before : Store ctx × model.HiddenState =>
    let actual := scanSlotStep (model := model) spec base cells before.1
    ((actual.1, before.2), actual.2)
  have iterateJoint (steps : Nat) (store : Store ctx) (hidden : model.HiddenState) :
      (fun before => (jointStep before).1)^[steps] (store, hidden) =
        ((fun current => (scanSlotStep (model := model) spec base cells current).1)^[steps] store,
          hidden) := by
    induction steps with
    | zero => rfl
    | succ steps ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  refine (Circuit.execute_iterate_mapClassical
    (environment := environment) (scanSlot (model := model) spec base cells)
    jointStep (fun reference _history _ current => nativeScan_slot_execute spec base cells
      reference current) fuel Reference state).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  simp only [iterateJoint, jointStep]

/-- An actual inactive slot leaves the entire real store unchanged. -/
lemma nativeScan_slot_inactive (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx)
    (inactive : store.read (cellRead cells.cursor.active) = .bit false) :
    (scanSlotStep (model := model) spec base cells store).1 = store := by
  change (activityChoiceStep (model := model) spec base cells
    (store.read (cellRead cells.cursor.active)) store).1 = store
  exact congrArg
    (fun value => (activityChoiceStep (model := model) spec base cells value store).1) inactive

/-- The selected inactive branch contributes no synthetic arithmetic or padded event. -/
lemma nativeScan_inactive_eventTrace (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (path : (activityChoice (model := model) spec base cells (.bit false)).Path) :
    (activityChoice (model := model) spec base cells (.bit false)).eventTrace path = [] := rfl

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native
