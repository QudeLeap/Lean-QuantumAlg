/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Depth

/-!
# Actual serial depth of complete runtime recovery

Dependent candidate, exponent, comparison and chosen cursor stages are
charged in their real order. Inactive slots contribute zero duration. The
complete allowance includes genuine initialization and final packing.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth width phaseBits : Nat}

/-- Candidate materialization, modular validation and selection all contribute to visit depth. -/
lemma nativeRecovery_visit_unitDepth_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (division : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (path : (visitWithDivision (model := model) modulus base cells division).Path) :
    (visitWithDivision (model := model) modulus base cells division).depth (fun _ => 1) path ≤
      15 + 6 * width := by
  change (candidatePrefix (model := model) (cellRead cells.cursor.numerator)
    (cellRead cells.cursor.denominator)
    (cellRead cells.cursor.previous) (cellRead cells.cursor.older) division
    cells.cursor.candidate).depth (fun _ => 1) path.1 +
    ((validate (model := model) modulus base (cellRead cells.cursor.candidate)
      cells.zero cells.one cells.power
      cells.positive cells.valid).depth (fun _ => 1) path.2.1 +
      (selectCandidate (model := model) cells
        (.second (cellRead division))).depth (fun _ => 1) path.2.2) ≤ _
  rw [nativeCandidatePrefix_unitDepth, nativeValidation_unitDepth]
  have powered := Modular.NativePower.Runtime.Borrowed.into_unitDepth_le (model := model)
    modulus base
    (cellRead cells.cursor.candidate) cells.power path.2.1.1
  have selected := nativeRecovery_selection_unitDepth_le (model := model)
    cells (.second (cellRead division))
    path.2.2
  omega

/-- Lexical allocation adds no depth to the actual active visit. -/
lemma nativeRecovery_activeVisit_unitDepth_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (path : (activeVisit (model := model) modulus base cells).Path) :
    (activeVisit (model := model) modulus base cells).depth (fun _ => 1) path ≤
      15 + 6 * width :=
  nativeRecovery_visit_unitDepth_le
    (modulus.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh)
    (base.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh)
    (cells.underWorkspace ctx.canonicalFreshKey (cursorDivisionShape width)
      ctx.canonicalFreshKey_fresh) (scanDivisionCell ctx width) path

/-- Only the actual active branch contributes visit depth. -/
lemma nativeRecovery_slot_unitDepth_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (path : (scanSlot (model := model) modulus base cells).Path) :
    (scanSlot (model := model) modulus base cells).depth (fun _ => 1) path ≤
      15 + 6 * width := by
  cases path with
  | inr _ => exact Nat.zero_le _
  | inl path => exact nativeRecovery_activeVisit_unitDepth_le modulus base cells path

/-- The actual finite path vector has the sum of its slot dependency depths. -/
lemma nativeRecovery_scan_unitDepth_le (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (count : Nat)
    (path : (scan (model := model) modulus base cells count).Path) :
    (scan (model := model) modulus base cells count).depth (fun _ => 1) path ≤
      count * (15 + 6 * width) := by
  change 0 + ∑ index : Fin count,
    (scanSlot (model := model) modulus base cells).depth (fun _ => 1) (path index) ≤ _
  rw [Nat.zero_add]
  calc
    _ ≤ ∑ _index : Fin count, (15 + 6 * width) :=
      Finset.sum_le_sum fun index _ =>
        nativeRecovery_slot_unitDepth_le modulus base cells (path index)
    _ = _ := by simp

private lemma recovery_body_unitDepth_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (recoveryBody (model := model) modulus base sample output).Path) :
    (recoveryBody (model := model) modulus base sample output).depth (fun _ => 1) path ≤
      unitDepthBound phaseBits := by
  change (initializeScan (model := model) ctx modulusWidth phaseBits sample).depth
    (fun _ => 1) path.1 +
    ((scan (model := model)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
      (recoveryCells ctx modulusWidth (phaseBits + 1))
      (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits)).depth
        (fun _ => 1) path.2.1 + 1) ≤ _
  have initialized := nativeRecovery_initialization_unitDepth_le (model := model)
    sample path.1
  have scanned := nativeRecovery_scan_unitDepth_le (model := model)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
    (recoveryCells ctx modulusWidth (phaseBits + 1))
    (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits) path.2.1
  unfold unitDepthBound
  change _ ≤ 2 * (phaseBits + 1) * (15 + 6 * (phaseBits + 1)) at scanned
  omega

/-- Complete actual recovery obeys its independent setup, scan and packing duration bound. -/
lemma nativeRecovery_into_unitDepth_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (into (model := model) modulus base sample output).Path) :
    (into (model := model) modulus base sample output).depth (fun _ => 1) path ≤
      unitDepthBound phaseBits :=
  recovery_body_unitDepth_le modulus base sample output path

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
