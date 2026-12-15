/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Placement
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record

/-!
# Genuine activity-gated runtime recovery iteration

Every slot reads the actual activity latch and every active visit reads the
same caller modulus reference. Inactive slots are identity with no synthetic
arithmetic or trace padding. The full store and each real slot path stay tied.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- Only the actual true activity branch invokes a lexical candidate visit. -/
def activityChoice (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (value : CShape.Value .bit) : Circuit model ctx ctx :=
  if value.toBool then activeVisit (model := model) modulus base cells else .id ctx

/-- The concrete selected activity update and its actual branch path. -/
def activityChoiceStep (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (value : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (activityChoice (model := model) modulus base cells value).Path :=
  match value with
  | .bit false => (store, ())
  | .bit true => activeVisitStep (model := model) modulus base cells store

/-- Every actual finite slot first reads the current stored activity latch. -/
def scanSlot (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) : Circuit model ctx ctx :=
  .ifBit (cellRead cells.cursor.active) (activeVisit (model := model) modulus base cells) (.id ctx)

/-- Keep the actual chosen child's complete path in the fixed activity test. -/
private def scanSlotPath (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (value : CShape.Value .bit)
    (path : (activityChoice (model := model) modulus base cells value).Path) :
    (scanSlot (model := model) modulus base cells).Path := by
  cases value with
  | bit value =>
      cases value
      · exact Sum.inr path
      · exact Sum.inl path

/-- Concrete slot record, including the activity value read from its real incoming store. -/
def scanSlotStep (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx) :
    Store ctx × (scanSlot (model := model) modulus base cells).Path :=
  let value := store.read (cellRead cells.cursor.active)
  let selected := activityChoiceStep (model := model) modulus base cells value store
  (selected.1, scanSlotPath modulus base cells value selected.2)

/-- The actual slot executes precisely the branch selected by its real activity read. -/
lemma nativeScan_slot_execute (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (scanSlot (model := model) modulus base cells).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((scanSlotStep (model := model) modulus base cells entry.1).1,
          (entry.2.1, (entry.2.2,
            (scanSlotStep (model := model) modulus base cells entry.1).2)))) := by
  refine (Circuit.execute_ifBitStoreRecord (cellRead cells.cursor.active)
    (activeVisit (model := model) modulus base cells) (.id ctx) environment
    (activeVisitStep (model := model) modulus base cells) (fun current => (current, ()))
    (fun reference {_} _ current => nativeScan_activeVisit_execute modulus base cells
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
def scan (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (fuel : Nat) : Circuit model ctx ctx :=
  .iterate fuel (scanSlot (model := model) modulus base cells)

/-- The only interpreter's final store and every actual finite slot path are correlated. -/
lemma nativeScan_execute (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (fuel : Nat)
    {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (scan (model := model) modulus base cells fuel).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((fun store => (scanSlotStep (model := model) modulus base cells store).1)^[fuel] entry.1,
          (entry.2.1, (entry.2.2, fun index : Fin fuel =>
            (scanSlotStep (model := model) modulus base cells
              ((fun store => (scanSlotStep (model := model) modulus base cells store).1)^[index.val]
                entry.1)).2)))) := by
  let jointStep := fun before : Store ctx × model.HiddenState =>
    let actual := scanSlotStep (model := model) modulus base cells before.1
    ((actual.1, before.2), actual.2)
  have iterateJoint (steps : Nat) (store : Store ctx) (hidden : model.HiddenState) :
      (fun before => (jointStep before).1)^[steps] (store, hidden) =
        ((fun current => (scanSlotStep (model := model) modulus base cells current).1)^[steps]
          store,
          hidden) := by
    induction steps with
    | zero => rfl
    | succ steps ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  refine (Circuit.execute_iterate_mapClassical
    (environment := environment) (scanSlot (model := model) modulus base cells)
    jointStep (fun reference _history _ current => nativeScan_slot_execute modulus base cells
      reference current) fuel Reference state).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  simp only [iterateJoint, jointStep]

/-- An actual inactive slot leaves the entire real store unchanged. -/
lemma nativeScan_slot_inactive (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx)
    (inactive : store.read (cellRead cells.cursor.active) = .bit false) :
    (scanSlotStep (model := model) modulus base cells store).1 = store := by
  change (activityChoiceStep (model := model) modulus base cells
    (store.read (cellRead cells.cursor.active)) store).1 = store
  exact congrArg
    (fun value => (activityChoiceStep (model := model) modulus base cells value store).1) inactive

/-- The selected inactive branch contributes no synthetic arithmetic or padded event. -/
lemma nativeScan_inactive_eventTrace (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (path : (activityChoice (model := model) modulus base cells (.bit false)).Path) :
    (activityChoice (model := model) modulus base cells (.bit false)).eventTrace path = [] := rfl

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
