/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Resources

/-!
# Complete accounting for the retained small-order prefix

The decision and optional result stay resident. The cutoff's bound word is
released before the selected scan, so those temporary allowances combine by
maximum. Every existing caller entry is included in resident and auxiliary
peaks. The same actual paths supply native events and serial depth.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

noncomputable section

/-- Both actually retained cells count, including the optional-result tag. -/
def retainedSpace (kind : ProblemKind) (capacity : Nat) : SpacePool kind :=
  SpacePool.ofShape .bit + SpacePool.ofShape (outputShape capacity)

/-- The decision word and scan workspace have disjoint lifetimes. -/
def activeSpace (kind : ProblemKind) (width capacity : Nat) : SpacePool kind :=
  SpacePool.max (((Cutoff.scratchShapes capacity).map SpacePool.ofShape).sum)
    (Scan.Input.scratchSpace kind width capacity (capacity + 4))

/-- Each actual path pays the decision and at most one bounded scan. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (width capacity : Nat) :
    ResourcePool model :=
  Cutoff.envelope model capacity + Scan.Input.envelope model width capacity (capacity + 4)

/-- The retained result and decision coexist with the complete caller space. -/
lemma post_residentSpace {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    (post ctx capacity).residentSpace = retainedSpace kind capacity + ctx.residentSpace := by
  unfold post resultCtx retainedSpace
  rw [RuntimeCtx.residentSpace_addRetained, RuntimeCtx.residentSpace_addRetained]
  exact (add_assoc _ _ _).symm

/-- Both retained cells retain their auxiliary ownership classification. -/
lemma post_auxiliarySpace {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :
    (post ctx capacity).auxiliarySpace = retainedSpace kind capacity + ctx.auxiliarySpace := by
  unfold post resultCtx retainedSpace
  rw [RuntimeCtx.auxiliarySpace_addRetained, RuntimeCtx.auxiliarySpace_addRetained]
  exact (add_assoc _ _ _).symm

/-- The exact retained classical payload is the scalar capacity plus six bits. -/
lemma retainedSpace_classicalBits (kind : ProblemKind) (capacity : Nat) :
    retainedSpace kind capacity .classicalBits = capacity + 6 := by
  change 1 + (1 + (capacity + 4)) = capacity + 6
  omega

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The real paid decision precedes the selected child's native duration. -/
def depthBound (duration : Resource.Event model → Nat) (width capacity : Nat) : Nat :=
  Cutoff.depthBound duration capacity +
    Scan.Input.depthBound duration width capacity (capacity + 4)

private lemma selected_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (selected (model := model) input flag output).Path) :
    (selected (model := model) input flag output).resourcePool path ≤
      Scan.Input.envelope model width capacity (capacity + 4) := by
  cases path with
  | inl child => exact Scan.Input.into_pool_le input output child
  | inr child => exact zero_le

/-- The same original order comparison and actual scan bound every real body path. -/
lemma body_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (body (model := model) input flag output).Path) :
    (body (model := model) input flag output).resourcePool path ≤
      envelope model width capacity := by
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (Cutoff.into_pool_le _ flag path.1)
    (selected_pool_le input flag output path.2)

/-- Real retention emits no native events; all decision and scan events remain charged. -/
lemma code_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) input).Path) :
    (code (model := model) input).resourcePool path ≤ envelope model width capacity := by
  exact body_pool_le (liftInput capacity input) (flagRef ctx capacity) (resultRef ctx capacity)
    path.2

private lemma selected_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (duration : Resource.Event model → Nat)
    (path : (selected (model := model) input flag output).Path) :
    (selected (model := model) input flag output).depth duration path ≤
      Scan.Input.depthBound duration width capacity (capacity + 4) := by
  cases path with
  | inl child => exact Scan.Input.into_depth_le input output duration child
  | inr child => exact Nat.zero_le _

/-- Both native stages retain their actual serial dependency. -/
lemma body_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) input flag output).Path) :
    (body (model := model) input flag output).depth duration path ≤
      depthBound duration width capacity := by
  exact Nat.add_le_add (Cutoff.into_depth_le _ flag duration path.1)
    (selected_depth_le input flag output duration path.2)

/-- Allocated cells add space and syntax; the native duration bound is unchanged. -/
lemma code_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (duration : Resource.Event model → Nat) (path : (code (model := model) input).Path) :
    (code (model := model) input).depth duration path ≤ depthBound duration width capacity := by
  change 0 + _ ≤ _
  rw [Nat.zero_add]
  exact body_depth_le (liftInput capacity input) (flagRef ctx capacity) (resultRef ctx capacity)
    duration path.2

private lemma selected_resident_le
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (selected (model := model) input flag output).Path) :
    (selected (model := model) input flag output).peakResidentSpace path ≤
      activeSpace model.kind width capacity + ctx.residentSpace := by
  cases path with
  | inl child =>
      exact (Scan.Input.into_resident_le input output child).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)
  | inr child =>
      exact (Circuit.peakResidentSpace_id child).le.trans
        (le_add_of_nonneg_left zero_le)

private lemma selected_auxiliary_le
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (selected (model := model) input flag output).Path) :
    (selected (model := model) input flag output).peakAuxiliarySpace path ≤
      activeSpace model.kind width capacity + ctx.auxiliarySpace := by
  cases path with
  | inl child =>
      exact (Scan.Input.into_auxiliary_le input output child).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)
  | inr child =>
      exact (Circuit.peakAuxiliarySpace_id child).le.trans
        (le_add_of_nonneg_left zero_le)

/-- The decision bound and selected search share the complete caller and reuse temporary space. -/
lemma body_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (body (model := model) input flag output).Path) :
    (body (model := model) input flag output).peakResidentSpace path ≤
      activeSpace model.kind width capacity + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Cutoff.into_resident_le _ flag path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact selected_resident_le input flag output path.2

/-- Auxiliary peaks likewise combine nonoverlapping decision and scan workspaces by maximum. -/
lemma body_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity))
    (path : (body (model := model) input flag output).Path) :
    (body (model := model) input flag output).peakAuxiliarySpace path ≤
      activeSpace model.kind width capacity + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Cutoff.into_auxiliary_le _ flag path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact selected_auxiliary_le input flag output path.2

omit [BitWord.Selected model] in
private lemma allocate_resident_le (ctx : RuntimeCtx model.kind) (capacity : Nat)
    (path : (allocate (model := model) ctx capacity).Path) :
    (allocate (model := model) ctx capacity).peakResidentSpace path ≤
      (post ctx capacity).residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (Circuit.peakResidentSpace_retain _ _ _ path.1).le.trans ?_
    rw [post, RuntimeCtx.residentSpace_addRetained]
    exact le_add_of_nonneg_left zero_le
  · exact (Circuit.peakResidentSpace_retain _ _ _ path.2).le

omit [BitWord.Selected model] in
private lemma allocate_auxiliary_le (ctx : RuntimeCtx model.kind) (capacity : Nat)
    (path : (allocate (model := model) ctx capacity).Path) :
    (allocate (model := model) ctx capacity).peakAuxiliarySpace path ≤
      (post ctx capacity).auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (Circuit.peakAuxiliarySpace_retain _ _ _ path.1).le.trans ?_
    rw [post, RuntimeCtx.auxiliarySpace_addRetained]
    exact le_add_of_nonneg_left zero_le
  · exact (Circuit.peakAuxiliarySpace_retain _ _ _ path.2).le

/-- The complete resident bound includes both retained cells and all original caller resources. -/
lemma code_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) input).Path) :
    (code (model := model) input).peakResidentSpace path ≤
      activeSpace model.kind width capacity + retainedSpace model.kind capacity +
        ctx.residentSpace := by
  rw [add_assoc, ← post_residentSpace]
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (allocate_resident_le ctx capacity path.1).trans (le_add_of_nonneg_left zero_le)
  · exact body_resident_le (liftInput capacity input) (flagRef ctx capacity)
      (resultRef ctx capacity) path.2

/-- The auxiliary bound charges both retained cells with the complete lifetime maximum. -/
lemma code_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) input).Path) :
    (code (model := model) input).peakAuxiliarySpace path ≤
      activeSpace model.kind width capacity + retainedSpace model.kind capacity +
        ctx.auxiliarySpace := by
  rw [add_assoc, ← post_auxiliarySpace]
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (allocate_auxiliary_le ctx capacity path.1).trans (le_add_of_nonneg_left zero_le)
  · exact body_auxiliary_le (liftInput capacity input) (flagRef ctx capacity)
      (resultRef ctx capacity) path.2

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
