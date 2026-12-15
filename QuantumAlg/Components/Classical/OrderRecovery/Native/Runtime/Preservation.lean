/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Execution
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Preservation
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Frame
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Frame

/-!
# Full borrowed restoration of actual runtime recovery

Actual arithmetic writes and matched lexical scopes preserve all borrowed
classical cells, for arbitrary inputs. Together with the full interpreter
record this restores borrowed quantum systems and the external reference
jointly, without any modulus, source-input or correctness premise.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

private lemma visit_borrowed (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx (cursorDivisionShape candidateWidth)) (store : Store ctx) :
    (visitWithDivisionStep (model := model) modulus base cells division
      store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [visitWithDivisionStep, selectCandidateRecord, selection_borrowed,
    nativeValidation_borrowed_values, prefix_borrowed]

private lemma active_borrowed (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx) :
    (activeVisitStep (model := model) modulus base cells store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [activeVisitStep, Store.readBorrowedClassical_popWorkspace, visit_borrowed,
    Store.readBorrowedClassical_pushWorkspace]

private lemma activity_borrowed (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (value : CShape.Value .bit)
    (store : Store ctx) :
    (activityChoiceStep (model := model) modulus base cells value store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  cases value with
  | bit value => cases value <;> simp only [activityChoiceStep, active_borrowed]

/-- Every actual activity-gated slot preserves the full borrowed classical value. -/
lemma nativeRecovery_slot_borrowed_values
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (store : Store ctx) :
    (scanSlotStep (model := model) modulus base cells store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [scanSlotStep, activity_borrowed]

private lemma iteration_borrowed (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth) (count : Nat) (store : Store ctx) :
    ((fun initial => (scanSlotStep (model := model) modulus base cells initial).1)^[count]
      store).readBorrowedClassical =
      store.readBorrowedClassical := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply, ih, nativeRecovery_slot_borrowed_values]

private lemma body_borrowed {phaseBits : Nat}
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (store : Store (recoveryContext ctx modulusWidth (phaseBits + 1))) :
    (recoveryBodyStep (model := model) modulus base sample output store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [recoveryBodyStep, BitWord.instructionStep, Store.readBorrowedClassical_applyOp,
    iteration_borrowed,
    initialization_borrowed]

/-- Complete recovery preserves all borrowed classical values without an input restriction. -/
lemma nativeRecovery_into_borrowed_values {phaseBits : Nat}
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (store : Store ctx) :
    (intoStep (model := model) modulus base sample output store).1.readBorrowedClassical =
      store.readBorrowedClassical :=
  scope_borrowed ctx modulusWidth (phaseBits + 1) recoveryFields
    (recoveryBody (model := model) modulus base sample output)
    (recoveryBodyStep (model := model) modulus base sample output)
    (body_borrowed modulus base sample output) store

/-- The same complete execution jointly restores all borrowed classical/quantum/reference data. -/
lemma nativeRecovery_into_borrowedRestored {phaseBits : Nat}
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) modulus base sample output).BorrowedRestored Reference state
      ((into (model := model) modulus base sample output).execute environment Reference state) := by
  rw [Circuit.BorrowedRestored, observeBorrowedAfter_sameContext, nativeRecovery_into_execute]
  refine Eq.trans ?_ (observeBorrowed_mapClassical (ctx := ctx) (Reference := Reference)
    (H := model.HiddenState × History)
    (K := model.HiddenState ×
      (History × (into (model := model) modulus base sample output).Path)) state
    (fun entry => ((intoStep (model := model) modulus base sample output entry.1).1,
      (entry.2.1, (entry.2.2,
        (intoStep (model := model) modulus base sample output entry.1).2))))
    (fun entry => nativeRecovery_into_borrowed_values modulus base sample output entry.1))
  congr 1
  congr 1
  exact Subsingleton.elim _ _

/-- The actual complete routine changes no original structural read outside its output cell. -/
lemma nativeRecovery_into_read_other {phaseBits : Nat}
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    {shape : CShape} (other : CInputRef ctx shape)
    (separate : output.key ∉ other.storageKeys) (store : Store ctx) :
    (intoStep (model := model) modulus base sample output store).1.read other =
      store.read other := by
  have outputFree : (packRecoveredOp (modulusWidth := modulusWidth) output).outputRef.key ∉
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields other).storageKeys := by
    change (writeUnderRecoveryFields modulusWidth (phaseBits + 1) recoveryFields output).key ∉
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields other).storageKeys
    rw [nativeRecovery_writeUnderFields_key, nativeRecovery_underFields_keys]
    exact separate
  change (scopeRecoveryStep ctx modulusWidth (phaseBits + 1) recoveryFields
    (recoveryBody (model := model) modulus base sample output)
    (recoveryBodyStep (model := model) modulus base sample output) store).1.read
      other = _
  rw [nativeRecovery_scope_store, nativeRecovery_leave_read]
  change (((fun initial => (scanSlotStep (model := model)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
    (recoveryCells ctx modulusWidth (phaseBits + 1)) initial).1)^[
      ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits]
      (initializeScanStep (model := model) ctx modulusWidth phaseBits sample
        (enterRecoveryFields modulusWidth (phaseBits + 1) recoveryFields store)).1).applyOp
          (packRecoveredOp output)).read
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields other) = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ outputFree]
  exact (nativeScan_iterate_read_other
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
    (recoveryCells ctx modulusWidth (phaseBits + 1))
    (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields other)
    (nativeRecovery_scan_input_separate modulusWidth (phaseBits + 1) other)
    (initializeScanStep (model := model) ctx modulusWidth phaseBits sample
      (enterRecoveryFields modulusWidth (phaseBits + 1) recoveryFields store)).1).trans
      (nativeRecovery_initialize_read_original modulusWidth phaseBits sample store other)

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
