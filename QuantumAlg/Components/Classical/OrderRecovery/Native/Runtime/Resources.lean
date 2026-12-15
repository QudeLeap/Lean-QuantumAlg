/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.ClassicalCounts

/-!
# Actual-path event bounds of complete runtime recovery

The genuine candidate prefix, runtime power, stored comparisons and chosen
cursor update compose on one actual path. Inactive slots emit nothing; all
real initialization and final option-packing events remain counted.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth width phaseBits : Nat}

/-- Actual division and validation compose with the selected cursor update. -/
lemma nativeRecovery_visit_pool_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (division : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (path : (visitWithDivision (model := model) modulus base cells division).Path) :
    (visitWithDivision (model := model) modulus base cells division).resourcePool path ≤
      visitEnvelope model modulusWidth width := by
  change ResourcePool.ofList
    ((candidatePrefix (model := model) (cellRead cells.cursor.numerator)
      (cellRead cells.cursor.denominator)
      (cellRead cells.cursor.previous) (cellRead cells.cursor.older) division
      cells.cursor.candidate).eventTrace path.1 ++
      ((validate (model := model) modulus base (cellRead cells.cursor.candidate)
        cells.zero cells.one cells.power cells.positive cells.valid).eventTrace path.2.1 ++
        (selectCandidate (model := model) cells
          (.second (cellRead division))).eventTrace path.2.2)) ≤ _
  rw [nativeCandidatePrefix_eventTrace, nativeValidation_eventTrace]
  simp only [ResourcePool.ofList_append, visitEnvelope]
  exact add_le_add le_rfl (add_le_add
    (add_le_add (Modular.NativePower.Runtime.Borrowed.into_pool_le modulus base
      (cellRead cells.cursor.candidate) cells.power path.2.1.1) le_rfl)
    (nativeRecovery_selection_pool_le cells (.second (cellRead division)) path.2.2))

/-- The lexical division pair adds no event beyond its real visit. -/
lemma nativeRecovery_activeVisit_pool_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (path : (activeVisit (model := model) modulus base cells).Path) :
    (activeVisit (model := model) modulus base cells).resourcePool path ≤
      visitEnvelope model modulusWidth width :=
  nativeRecovery_visit_pool_le
    (modulus.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh)
    (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh)
    (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh) (scanDivisionCell ctx width) path

/-- A real inactive slot emits nothing; an active slot uses one visit allowance. -/
lemma nativeRecovery_slot_pool_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (path : (scanSlot (model := model) modulus base cells).Path) :
    (scanSlot (model := model) modulus base cells).resourcePool path ≤
      visitEnvelope model modulusWidth width := by
  cases path with
  | inr _ => exact zero_le
  | inl path => exact nativeRecovery_activeVisit_pool_le modulus base cells path

/-- Actual finite iteration consumes at most one independent allowance per slot. -/
lemma nativeRecovery_scan_pool_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (count : Nat) :
    ∀ path : (scan (model := model) modulus base cells count).Path,
      (scan (model := model) modulus base cells count).resourcePool path ≤
        ResourcePool.scale count (visitEnvelope model modulusWidth width) := by
  induction count with
  | zero => intro path; exact le_rfl
  | succ count ih =>
      intro path
      change ResourcePool.ofList ((List.ofFn (fun index : Fin (count + 1) =>
        (scanSlot (model := model) modulus base cells).eventTrace (path index))).flatten) ≤ _
      rw [List.ofFn_succ, List.flatten_cons, ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (nativeRecovery_slot_pool_le modulus base cells (path 0))
        (ih (fun index => path index.succ))

/-- The complete native body satisfies the fixed source-width budget on every path. -/
lemma nativeRecovery_body_pool_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (recoveryBody (model := model) modulus base sample output).Path) :
    (recoveryBody (model := model) modulus base sample output).resourcePool path ≤
      eventEnvelope model modulusWidth phaseBits := by
  simp only [Circuit.resourcePool, recoveryBody, Circuit.eventTrace,
    BitWord.bitWord_instruction_eventTrace]
  change ResourcePool.ofList
    ((initializeScan (model := model) ctx modulusWidth phaseBits sample).eventTrace path.1 ++
      ((scan (model := model)
        (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
        (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
        (recoveryCells ctx modulusWidth (phaseBits + 1))
        (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits)).eventTrace
          path.2.1 ++
        [.classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.nominalEncoding (.packOption (phaseBits + 1))))])) ≤ _
  simp only [ResourcePool.ofList_append, eventEnvelope]
  exact add_le_add (nativeRecovery_initialization_pool_le sample path.1)
    (add_le_add (nativeRecovery_scan_pool_le
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
      (recoveryCells ctx modulusWidth (phaseBits + 1))
      (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits) path.2.1) le_rfl)

/-- Matching scopes add no hidden native event to the complete actual recovery program. -/
lemma nativeRecovery_into_pool_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (into (model := model) modulus base sample output).Path) :
    (into (model := model) modulus base sample output).resourcePool path ≤
      eventEnvelope model modulusWidth phaseBits :=
  nativeRecovery_body_pool_le modulus base sample output path

private lemma powerEnvelope_classicalCount (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (Modular.NativePower.Runtime.eventEnvelope model modulusWidth width) = 4 + 6 * width := by
  simp [Modular.NativePower.Runtime.eventEnvelope, Modular.NativePower.exponentEnvelope,
    Modular.NativePower.bitEnvelope, Modular.NativePower.multiplyEnvelope,
    ResourcePool.scale, Resource.Event.classicalOperationWeight]
  omega

/-- The independent visit allowance contains every actual runtime and selection coordinate. -/
lemma visitEnvelope_classicalCount (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (visitEnvelope model modulusWidth width) = 17 + 6 * width := by
  simp [visitEnvelope, candidateEvents, validationEvents, powerEnvelope_classicalCount,
    selectionEnvelope_classicalCount, Resource.Event.classicalOperationWeight]
  omega

/-- Complete classical weight includes original initialization and the real terminal option pack. -/
lemma eventEnvelope_classicalCount (model : ExecutionModel) [BitWord.Selected model]
    (modulusWidth phaseBits : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (eventEnvelope model modulusWidth phaseBits) =
      4 * (phaseBits + 1) + 4 + 2 * (phaseBits + 1) * (17 + 6 * (phaseBits + 1)) := by
  simp only [eventEnvelope, ResourcePool.weightedCount_add,
    initializationEnvelope_classicalCount, ResourcePool.scale,
    ResourcePool.weightedCount_nsmul, visitEnvelope_classicalCount,
    ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight, Nat.mul_one]
  omega

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
