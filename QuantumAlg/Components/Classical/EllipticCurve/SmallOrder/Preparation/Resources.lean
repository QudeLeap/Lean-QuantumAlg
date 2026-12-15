/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Resources

/-!
# Complete costs of the paid decision and selected actual preparation

The small arm's empty retained cells still occupy real storage. Both arms use
the same full output context, and all original resident/auxiliary roles and
the prefix's retained scalar and flag remain live. Native event envelopes and
arbitrary event durations concern this exact program and its actual paths.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

attribute [local implicit_reducible] blank OffsetPoint.Runtime.Preparation.post

/-- Even the small arm retains every real raw-offset and table cell. -/
def blankSpace (kind : ProblemKind) (width baseCount : Nat) : SpacePool kind :=
  ((WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))).map SpacePool.ofShape).sum +
    SpacePool.ofShape (PointEquality.RawPointShape width)

/-- The two sequential preparation phases reuse their temporary storage. -/
def additionalSpace (kind : ProblemKind) (width capacity baseCount : Nat) : SpacePool kind :=
  SpacePool.max (Prefix.activeSpace kind width capacity)
    (OffsetPoint.Runtime.Preparation.additionalSpace kind width capacity baseCount) +
      Prefix.retainedSpace kind capacity

/-- The paid comparison/search and every real large-arm native event are included. -/
def envelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity baseCount : Nat) : ResourcePool model :=
  Prefix.envelope model width capacity +
    OffsetPoint.Runtime.Preparation.envelope model width capacity baseCount

/-- Empty cells fit the same large-arm storage allowance without being treated as free. -/
lemma blankSpace_le (kind : ProblemKind) (width capacity baseCount : Nat) :
    blankSpace kind width baseCount ≤
      OffsetPoint.Runtime.Preparation.additionalSpace kind width capacity baseCount := by
  intro axis
  change _ + _ ≤ Nat.max _ (_ + _) + _
  exact Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_max_right _ _)) _

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

omit [BitWord.Selected model] in
/-- Actual classical retain instructions emit no native service event. -/
lemma blank_pool (ctx : RuntimeCtx model.kind) (width baseCount : Nat)
    (path : (blank (model := model) ctx width baseCount).Path) :
    (blank (model := model) ctx width baseCount).resourcePool path = 0 := by
  change ResourcePool.ofList ([] ++
    (RetainedCells.allocate (model := model) (OffsetPoint.Runtime.resultCtx ctx width)
      (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).eventTrace path.2) = _
  rw [RetainedCells.allocate_eventTrace]
  rfl

omit [BitWord.Selected model] in
/-- The complete small arm's actual resident peak includes every empty returned cell. -/
lemma blank_resident_le (ctx : RuntimeCtx model.kind) (width baseCount : Nat)
    (path : (blank (model := model) ctx width baseCount).Path) :
    (blank (model := model) ctx width baseCount).peakResidentSpace path ≤
      blankSpace model.kind width baseCount + ctx.residentSpace := by
  have first := Circuit.peakResidentSpace_retain (model := model) (ctx := ctx)
    ctx.canonicalFreshKey (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh path.1
  have second := RetainedCells.allocate_peakResidentSpace (model := model)
    (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))) path.2
  rw [RetainedCells.context_residentSpace, RuntimeCtx.residentSpace_addRetained] at second
  have whole := Circuit.peakResidentSpace_seq
    (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh)
    (RetainedCells.allocate (model := model) (OffsetPoint.Runtime.resultCtx ctx width)
      (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · exact first.le.trans (by
      rw [RuntimeCtx.residentSpace_addRetained]
      intro axis
      exact Nat.add_le_add_right (Nat.le_add_left _ _) _)
  · intro axis
    exact (second axis).trans_eq (Nat.add_assoc _ _ _).symm

omit [BitWord.Selected model] in
/-- Auxiliary ownership separately charges the same actual small-arm retained storage. -/
lemma blank_auxiliary_le (ctx : RuntimeCtx model.kind) (width baseCount : Nat)
    (path : (blank (model := model) ctx width baseCount).Path) :
    (blank (model := model) ctx width baseCount).peakAuxiliarySpace path ≤
      blankSpace model.kind width baseCount + ctx.auxiliarySpace := by
  have first := Circuit.peakAuxiliarySpace_retain (model := model) (ctx := ctx)
    ctx.canonicalFreshKey (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh path.1
  have second := RetainedCells.allocate_peakAuxiliarySpace (model := model)
    (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))) path.2
  rw [RetainedCells.context_auxiliarySpace, RuntimeCtx.auxiliarySpace_addRetained] at second
  have whole := Circuit.peakAuxiliarySpace_seq
    (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh)
    (RetainedCells.allocate (model := model) (OffsetPoint.Runtime.resultCtx ctx width)
      (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · exact first.le.trans (by
      rw [RuntimeCtx.auxiliarySpace_addRetained]
      intro axis
      exact Nat.add_le_add_right (Nat.le_add_left _ _) _)
  · intro axis
    exact (second axis).trans_eq (Nat.add_assoc _ _ _).symm

private lemma selected_pool_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) (path : (selected (model := model) baseCount input flag).Path) :
    (selected (model := model) baseCount input flag).resourcePool path ≤
      OffsetPoint.Runtime.Preparation.envelope model width capacity baseCount := by
  cases path with
  | inl child => exact (blank_pool ctx width baseCount child).le.trans zero_le
  | inr child => exact OffsetPoint.Runtime.Preparation.code_pool_le baseCount input child

/-- The same entire actual path pays both the prefix and its selected preparation. -/
lemma code_pool_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).resourcePool path ≤
      envelope model width capacity baseCount :=
  WindowTables.Accounting.seq_pool_le _ _ _ _ path (Prefix.code_pool_le input path.1)
    (selected_pool_le baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) path.2)

/-- Arbitrary nonnegative native durations use that exact complete path and charged pool. -/
lemma code_depth_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (duration : Resource.Event model → Nat) (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).depth duration path ≤
      ResourcePool.weightedCount duration (envelope model width capacity baseCount) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path (code_pool_le baseCount input path)

private lemma selected_resident_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) (path : (selected (model := model) baseCount input flag).Path) :
    (selected (model := model) baseCount input flag).peakResidentSpace path ≤
      OffsetPoint.Runtime.Preparation.additionalSpace model.kind width capacity baseCount +
        ctx.residentSpace := by
  cases path with
  | inl child =>
    exact (blank_resident_le ctx width baseCount child).trans
      (add_le_add (blankSpace_le model.kind width capacity baseCount) le_rfl)
  | inr child => exact OffsetPoint.Runtime.Preparation.code_resident_le baseCount input child

private lemma selected_auxiliary_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) (path : (selected (model := model) baseCount input flag).Path) :
    (selected (model := model) baseCount input flag).peakAuxiliarySpace path ≤
      OffsetPoint.Runtime.Preparation.additionalSpace model.kind width capacity baseCount +
        ctx.auxiliarySpace := by
  cases path with
  | inl child =>
    exact (blank_auxiliary_le ctx width baseCount child).trans
      (add_le_add (blankSpace_le model.kind width capacity baseCount) le_rfl)
  | inr child => exact OffsetPoint.Runtime.Preparation.code_auxiliary_le baseCount input child

/-- The original resident caller and both prefix cells stay charged throughout either arm. -/
lemma code_resident_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).peakResidentSpace path ≤
      additionalSpace model.kind width capacity baseCount + ctx.residentSpace := by
  have whole := Circuit.peakResidentSpace_seq (Prefix.code (model := model) input)
    (selected baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity))) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    exact (Prefix.code_resident_le input path.1 axis).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_max_left _ _) _) _)
  · have bound := selected_resident_le baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) path.2
    rw [Prefix.post_residentSpace] at bound
    intro axis
    refine (bound axis).trans ?_
    change _ + (_ + _) ≤ (Nat.max _ _ + _) + _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- The complete auxiliary role retains the same original ownership and real selected storage. -/
lemma code_auxiliary_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).peakAuxiliarySpace path ≤
      additionalSpace model.kind width capacity baseCount + ctx.auxiliarySpace := by
  have whole := Circuit.peakAuxiliarySpace_seq (Prefix.code (model := model) input)
    (selected baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity))) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · intro axis
    exact (Prefix.code_auxiliary_le input path.1 axis).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_max_left _ _) _) _)
  · have bound := selected_auxiliary_le baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) path.2
    rw [Prefix.post_auxiliarySpace] at bound
    intro axis
    refine (bound axis).trans ?_
    change _ + (_ + _) ≤ (Nat.max _ _ + _) + _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
