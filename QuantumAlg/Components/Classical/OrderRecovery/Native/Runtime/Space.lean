/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Space

/-!
# Simultaneously live storage of actual runtime recovery

The thirteen genuine fields enclose a real division pair in each active
visit. Candidate and runtime-power scratch are reused in sequence. Every
newly visited context is bounded with both resident and auxiliary roles
retained, without counting proof history as physical memory.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Modular.NativePower.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth width phaseBits : Nat}

/-- The direct divisor read saves the extended modulus word in the actual recovery. -/
def actualExtraClassicalBits (modulusWidth phaseBits : Nat) : Nat :=
  9 * (phaseBits + 1) + 2 * modulusWidth + 4 +
    max (phaseBits + 1) (7 * modulusWidth + 1)

private lemma validation_visited_fit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord width))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth)) (positive valid : CWriteRef ctx .bit)
    (path : (validate (model := model) modulus base candidate zero one power positive valid).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (validate (model := model) modulus base candidate zero one power
        positive valid).visitedContexts path) : Fits ctx visited (7 * modulusWidth + 1) := by
  have member : visited ∈ (Borrowed.into (model := model) modulus base candidate
    power).visitedContexts
      path.1 ++ [ctx, ctx, ctx] := by
    simpa only [validate, validationChecks, BitWord.instruction,
      Circuit.visitedContexts, List.cons_append,
      List.nil_append] using present
  rcases List.mem_append.mp member with powered | unchanged
  · exact Borrowed.into_visited_space modulus base candidate power
      path.1 visited powered
  · have same : visited = ctx := by simpa using unchanged
    subst visited
    exact fits_self _ _

private lemma visit_visited_fit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (division : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (path : (visitWithDivision (model := model) modulus base cells division).Path) (visited :
      RuntimeCtx model.kind)
    (present : visited ∈ (visitWithDivision (model := model) modulus base cells
      division).visitedContexts path) :
    Fits ctx visited (max width (7 * modulusWidth + 1)) := by
  change visited ∈
    (candidatePrefix (model := model) (cellRead cells.cursor.numerator) (cellRead
      cells.cursor.denominator)
      (cellRead cells.cursor.previous) (cellRead cells.cursor.older) division
      cells.cursor.candidate).visitedContexts path.1 ++
    ((validate (model := model) modulus base (cellRead cells.cursor.candidate) cells.zero cells.one
      cells.power
      cells.positive cells.valid).visitedContexts path.2.1 ++
      (selectCandidate (model := model) cells (.second (cellRead division))).visitedContexts
        path.2.2) at present
  rcases List.mem_append.mp present with first | rest
  · exact fits_mono (candidate_visited_fit _ _ _ _ _ _ path.1 visited first) (Nat.le_max_left _ _)
  · rcases List.mem_append.mp rest with validated | selected
    · exact fits_mono (validation_visited_fit _ _ _ _ _ _ _ _ path.2.1 visited validated)
        (Nat.le_max_right _ _)
    · rw [selection_visited_same cells (.second (cellRead division)) path.2.2 visited selected]
      exact fits_self _ _

private lemma active_visited_fit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (path : (activeVisit (model := model) modulus base
      cells).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈ (activeVisit (model := model) modulus base cells).visitedContexts path) :
    Fits ctx visited (2 * width + max width (7 * modulusWidth + 1)) := by
  change visited ∈ ctx :: ((placedVisit (model := model) modulus base cells).visitedContexts path ++
    [ctx]) at present
  rcases List.mem_cons.mp present with rfl | later
  · exact fits_self _ _
  · rcases List.mem_append.mp later with inner | released
    · have divisionFit : Fits ctx (scanDivisionCtx ctx width) (2 * width) := by
        simpa [scanDivisionCtx, cursorDivisionShape, Nat.two_mul] using
          fits_workspace ctx ctx.canonicalFreshKey (cursorDivisionShape width)
            ctx.canonicalFreshKey_fresh
      exact fits_trans divisionFit (visit_visited_fit _ _ _ _ path visited inner)
    · have same := List.mem_singleton.mp released
      subst visited
      exact fits_self _ _

private lemma slot_visited_fit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (path : (scanSlot (model := model) modulus base
      cells).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈ (scanSlot (model := model) modulus base cells).visitedContexts path) :
    Fits ctx visited (2 * width + max width (7 * modulusWidth + 1)) := by
  cases path with
  | inr _ =>
    have same : visited = ctx := List.mem_singleton.mp present
    subst visited
    exact fits_self _ _
  | inl path => exact active_visited_fit modulus base cells path visited present

private lemma scan_visited_fit (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (count : Nat)
    (path : (scan (model := model) modulus base cells count).Path) (visited : RuntimeCtx model.kind)
    (present : visited ∈ (scan (model := model) modulus base cells count).visitedContexts path) :
    Fits ctx visited (2 * width + max width (7 * modulusWidth + 1)) := by
  change visited ∈ ctx :: (List.ofFn (fun index : Fin count =>
    (scanSlot (model := model) modulus base cells).visitedContexts (path index))).flatten at present
  rcases List.mem_cons.mp present with rfl | repeated
  · exact fits_self _ _
  · rcases List.mem_flatten.mp repeated with ⟨contexts, member, contains⟩
    rcases List.mem_ofFn.mp member with ⟨index, rfl⟩
    exact slot_visited_fit modulus base cells (path index) visited contains

private lemma body_visited_fit
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (recoveryBody (model := model) modulus base sample output).Path) (visited : RuntimeCtx
      model.kind)
    (present : visited ∈ (recoveryBody (model := model) modulus base sample output).visitedContexts
      path) :
    Fits (recoveryContext ctx modulusWidth (phaseBits + 1)) visited
      (2 * (phaseBits + 1) + max (phaseBits + 1) (7 * modulusWidth + 1)) := by
  change visited ∈ (initializeScan (model := model) ctx modulusWidth phaseBits
    sample).visitedContexts path.1 ++
    ((scan (model := model)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
      (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
      (recoveryCells ctx modulusWidth (phaseBits + 1))
      (ClassicalAlgorithms.OrderRecovery.finiteCandidateFuel phaseBits)).visitedContexts
        path.2.1 ++ [recoveryContext ctx modulusWidth (phaseBits + 1)]) at present
  rcases List.mem_append.mp present with initialized | later
  · rw [initialization_visited_same sample path.1 visited initialized]
    exact fits_self _ _
  · rcases List.mem_append.mp later with scanned | packed
    · exact scan_visited_fit
        (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
        _ _ _ path.2.1 visited scanned
    · rw [List.mem_singleton.mp packed]
      exact fits_self _ _

/-- Every actually visited context respects the fixed simultaneous classical scratch allowance. -/
lemma nativeRecovery_into_visited_space_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (into (model := model) modulus base sample output).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈ (into (model := model) modulus base sample output).visitedContexts path) :
    visited.residentSpace ≤ ctx.residentSpace +
        SpacePool.ofShape (.bits (actualExtraClassicalBits modulusWidth phaseBits)) ∧
      visited.auxiliarySpace ≤ ctx.auxiliarySpace +
        SpacePool.ofShape (.bits (actualExtraClassicalBits modulusWidth phaseBits)) := by
  have actual := scope_visited_fit ctx modulusWidth (phaseBits + 1) recoveryFields
    (recoveryBody (model := model) modulus base sample output)
    (2 * (phaseBits + 1) + max (phaseBits + 1) (7 * modulusWidth + 1))
    (body_visited_fit modulus base sample output) path visited present
  have budgetEq : fieldBits modulusWidth (phaseBits + 1) recoveryFields +
      (2 * (phaseBits + 1) + max (phaseBits + 1) (7 * modulusWidth + 1)) =
        actualExtraClassicalBits modulusWidth phaseBits := by
    simp [fieldBits, recoveryFieldShape, actualExtraClassicalBits]
    omega
  rw [budgetEq] at actual
  exact actual

/-- The complete native recovery peak retains original storage and adds only the stated bits. -/
lemma nativeRecovery_into_resident_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (into (model := model) modulus base sample output).Path) :
    (into (model := model) modulus base sample output).peakResidentSpace path ≤
      ctx.residentSpace +
        SpacePool.ofShape (.bits (actualExtraClassicalBits modulusWidth phaseBits)) := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  exact (nativeRecovery_into_visited_space_le modulus base sample output path visited present).1

/-- The same actual execution gives the auxiliary peak, without counting history as live memory. -/
lemma nativeRecovery_into_auxiliary_le
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits))
    (path : (into (model := model) modulus base sample output).Path) :
    (into (model := model) modulus base sample output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace +
        SpacePool.ofShape (.bits (actualExtraClassicalBits modulusWidth phaseBits)) := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  exact (nativeRecovery_into_visited_space_le modulus base sample output path visited present).2

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
