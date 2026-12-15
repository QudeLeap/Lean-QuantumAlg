/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Iteration
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation.Laws
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan.Frame

/-!
# Exact original reads through runtime recovery scans

The same persistent cursor, result and validation destinations are the only
possible original writes. Every external read, including the actual modulus
and base when separate from those destinations, survives each real scan step.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- The full actual visit preserves every read outside its division pair and persistent writes. -/
lemma nativeScan_visit_read_other (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx (cursorDivisionShape candidateWidth))
    {shape : CShape} (other : CInputRef ctx shape)
    (divisionFree : division.key ∉ other.storageKeys)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ other.storageKeys) (store : Store ctx) :
    (visitWithDivisionStep (model := model) modulus base cells division store).1.read other =
      store.read other := by
  unfold visitWithDivisionStep selectCandidateRecord
  rw [selection_read_other cells _ _ other separate]
  rw [nativeValidation_read_other modulus base (cellRead cells.cursor.candidate)
    cells.zero cells.one cells.power cells.positive cells.valid other
    (separate _ (by simp [ScanCells.writeKeys]))
    (separate _ (by simp [ScanCells.writeKeys]))
    (separate _ (by simp [ScanCells.writeKeys]))]
  exact nativeCandidatePrefix_read_other (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator) (cellRead cells.cursor.previous)
    (cellRead cells.cursor.older) division cells.cursor.candidate other divisionFree
    (separate _ (by simp [ScanCells.writeKeys])) store

/-- Allocating and releasing the actual division pair preserves every external scan read. -/
lemma nativeScan_activeVisit_read_other (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) {shape : CShape}
    (other : CInputRef ctx shape)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ other.storageKeys) (store : Store ctx) :
    (activeVisitStep (model := model) modulus base cells store).1.read other =
      store.read other := by
  have liftedSeparate : ∀ key ∈
      (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
        ctx.canonicalFreshKey_fresh).writeKeys,
      key ∉ (other.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
        ctx.canonicalFreshKey_fresh).storageKeys := by
    simpa only [nativeScan_writeKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]
      using separate
  unfold activeVisitStep
  rw [Store.read_popWorkspace_underWorkspace]
  rw [nativeScan_visit_read_other _ _ _ _ _ (nativeScan_division_input_separate other)
    liftedSeparate]
  exact Store.read_pushWorkspace_underWorkspace _ _ _ _ other

private lemma activity_read_other (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (value : CShape.Value .bit)
    {shape : CShape} (other : CInputRef ctx shape)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ other.storageKeys) (store : Store ctx) :
    (activityChoiceStep (model := model) modulus base cells value store).1.read other =
      store.read other := by
  cases value with
  | bit value =>
      cases value
      · rfl
      · exact nativeScan_activeVisit_read_other modulus base cells other separate store

/-- The actual activity-gated slot preserves the same original structural reads. -/
lemma nativeScan_slot_read_other (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) {shape : CShape}
    (other : CInputRef ctx shape)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ other.storageKeys) (store : Store ctx) :
    (scanSlotStep (model := model) modulus base cells store).1.read other = store.read other :=
  activity_read_other modulus base cells (store.read (cellRead cells.cursor.active))
    other separate store

/-- Every finite number of actual scan slots preserves the same exact external values. -/
lemma nativeScan_iterate_read_other (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (fuel : Nat) {shape : CShape}
    (other : CInputRef ctx shape)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ other.storageKeys) (store : Store ctx) :
    ((fun initial => (scanSlotStep (model := model) modulus base cells initial).1)^[fuel]
      store).read other =
      store.read other := by
  induction fuel generalizing store with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply, ih,
        nativeScan_slot_read_other modulus base cells other separate]

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
