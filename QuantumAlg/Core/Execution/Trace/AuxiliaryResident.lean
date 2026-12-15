/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace

/-! # Auxiliary roles are contained in the same visited resident contexts -/

namespace QuantumAlg

namespace RuntimeEntry

private lemma auxiliarySpace_le_residentSpace {kind : ProblemKind} (entry : RuntimeEntry kind) :
    entry.auxiliarySpace ≤ entry.residentSpace := by
  cases entry with
  | storage _ role _ =>
      cases role <;> first | exact le_rfl | exact zero_le
  | borrowedLayout => exact zero_le
  | suppliedLayout => exact zero_le
  | ownedLayout => exact le_rfl
  | ownedCopies => exact le_rfl

end RuntimeEntry

namespace RuntimeCtx

/-- Each fixed-role auxiliary entry is part of the actual resident storage. -/
lemma auxiliarySpace_le_residentSpace {kind : ProblemKind} (ctx : RuntimeCtx kind) :
    ctx.auxiliarySpace ≤ ctx.residentSpace := by
  unfold auxiliarySpace residentSpace
  induction ctx.entries with
  | nil => exact le_rfl
  | cons entry rest inductionHypothesis =>
    intro axis
    exact Nat.add_le_add (entry.auxiliarySpace_le_residentSpace axis) (inductionHypothesis axis)

end RuntimeCtx

namespace Circuit

private lemma peak_auxiliary_le_resident {kind : ProblemKind}
    (contexts : List (RuntimeCtx kind)) :
    peak RuntimeCtx.auxiliarySpace contexts ≤ peak RuntimeCtx.residentSpace contexts := by
  induction contexts with
  | nil => exact le_rfl
  | cons ctx rest inductionHypothesis =>
    intro axis
    exact Nat.max_le.mpr ⟨
      (ctx.auxiliarySpace_le_residentSpace axis).trans (Nat.le_max_left _ _),
      (inductionHypothesis axis).trans (Nat.le_max_right _ _)⟩

/-- The same actual path counts only resident systems and cells as auxiliary. -/
lemma peakAuxiliarySpace_le_resident {model : ExecutionModel} {allowAllocation : Bool}
    {pre post : RuntimeCtx model.kind} (code : Circuit model pre post allowAllocation)
    (path : code.Path) : code.peakAuxiliarySpace path ≤ code.peakResidentSpace path :=
  peak_auxiliary_le_resident (code.visitedContexts path)

end Circuit

end QuantumAlg
