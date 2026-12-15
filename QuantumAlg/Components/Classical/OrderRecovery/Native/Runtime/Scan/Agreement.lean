/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Frame
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Agreement

/-!
# Complete-store agreement of the actual runtime recovery scan

The actual modulus read identifies the old mathematical modulus only in this
proof. Genuine candidate writes and lexical division preserve that read, so
each runtime validation and chosen cursor update returns the same store as
the original source-linked scan. Iteration retains this equality without any
caller-supplied action certificate. Actual paths and resource claims remain
those of the new runtime circuit and are not identified with the old paths.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth candidateWidth : Nat}

/-- Identical actual comparison writes follow the complete-store power agreement. -/
lemma validation_store_agrees (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (validateStep (model := model) modulus base candidate zero one power positive valid store).1 =
      (Native.validateStep (model := model) spec base candidate zero one power
        positive valid store).1 := by
  change (validationChecksStep (model := model) zero candidate (cellRead power) one
    positive valid
      (Modular.NativePower.Runtime.Borrowed.intoStep (model := model)
        modulus base candidate power store).1).1 =
    (validationChecksStep (model := model) zero candidate (cellRead power) one positive valid
      (Modular.NativePower.intoStep (model := model) spec base candidate power store).1).1
  rw [Modular.NativePower.Runtime.Borrowed.into_store_agrees spec modulus base candidate power
    store represented]

/-- The unchanged real prefix preserves the modulus and both scans choose the same actual arm. -/
lemma visit_store_agrees (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (division : CWriteRef ctx (cursorDivisionShape candidateWidth))
    (divisionFree : division.key ∉ modulus.storageKeys)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ modulus.storageKeys) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (visitWithDivisionStep (model := model) modulus base cells division store).1 =
      (Native.visitWithDivisionStep (model := model) spec base cells division store).1 := by
  let materialized := candidatePrefixStep (model := model)
    (cellRead cells.cursor.numerator) (cellRead cells.cursor.denominator)
    (cellRead cells.cursor.previous) (cellRead cells.cursor.older)
    division cells.cursor.candidate store
  have modulusAfter : materialized.1.read modulus = .unsignedWord spec.extendedWord :=
    (nativeCandidatePrefix_read_other (cellRead cells.cursor.numerator)
      (cellRead cells.cursor.denominator) (cellRead cells.cursor.previous)
      (cellRead cells.cursor.older) division cells.cursor.candidate modulus divisionFree
      (separate _ (by simp [ScanCells.writeKeys])) store).trans represented
  let finish := fun validated : Store ctx =>
    (selectionChoiceStep (model := model) cells (.second (cellRead division))
      (validated.read (cellRead cells.valid)) validated).1
  change finish (validateStep (model := model) modulus base (cellRead cells.cursor.candidate)
    cells.zero cells.one cells.power cells.positive cells.valid materialized.1).1 =
    finish (Native.validateStep (model := model) spec base (cellRead cells.cursor.candidate)
      cells.zero cells.one cells.power cells.positive cells.valid materialized.1).1
  rw [validation_store_agrees spec modulus base (cellRead cells.cursor.candidate)
    cells.zero cells.one cells.power cells.positive cells.valid materialized.1 modulusAfter]

/-- Lifting the original modulus through the genuine division workspace preserves agreement. -/
lemma active_visit_store_agrees (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ modulus.storageKeys) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (activeVisitStep (model := model) modulus base cells store).1 =
      (Native.activeVisitStep (model := model) spec base cells store).1 := by
  let lifted := modulus.underWorkspace ctx.canonicalFreshKey
    (cursorDivisionShape candidateWidth) ctx.canonicalFreshKey_fresh
  have liftedSeparate : ∀ key ∈
      (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
        ctx.canonicalFreshKey_fresh).writeKeys, key ∉ lifted.storageKeys := by
    simpa only [lifted, nativeScan_writeKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]
      using separate
  have actual := visit_store_agrees spec lifted
    (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    (scanDivisionCell ctx candidateWidth) (nativeScan_division_input_separate modulus)
    liftedSeparate
    (store.pushWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh)
    ((Store.read_pushWorkspace_underWorkspace _ _ _ _ modulus).trans represented)
  exact congrArg
    (Store.popWorkspace ctx.canonicalFreshKey (cursorDivisionShape candidateWidth)
      ctx.canonicalFreshKey_fresh) actual

/-- The two programs read the same real activity bit and return the same complete slot store. -/
lemma slot_store_agrees (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ modulus.storageKeys) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (scanSlotStep (model := model) modulus base cells store).1 =
      (Native.scanSlotStep (model := model) spec base cells store).1 := by
  change (activityChoiceStep (model := model) modulus base cells
    (store.read (cellRead cells.cursor.active)) store).1 =
    (Native.activityChoiceStep (model := model) spec base cells
      (store.read (cellRead cells.cursor.active)) store).1
  generalize store.read (cellRead cells.cursor.active) = value
  cases value with
  | bit value =>
      cases value
      · rfl
      · exact active_visit_store_agrees spec modulus base cells separate store represented

/-- Every finite actual iteration preserves the modulus and agrees on the complete final store. -/
lemma iterate_store_agrees (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth candidateWidth)
    (separate : ∀ key ∈ cells.writeKeys, key ∉ modulus.storageKeys) (count : Nat)
    (store : Store ctx) (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (fun current => (scanSlotStep (model := model) modulus base cells current).1)^[count] store =
      (fun current => (Native.scanSlotStep (model := model) spec base cells current).1)^[count]
        store := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [ih _ ((nativeScan_slot_read_other modulus base cells modulus separate store).trans
        represented)]
      rw [slot_store_agrees spec modulus base cells separate store represented]

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
