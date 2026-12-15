/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Dispatch.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Infinity.Resources

/-!
# Actual stored-field resources of complete classical point addition

The actual classifier precedes exactly one complete arm. Native events and
serial durations add its allowance to the nested arm maximum. The
actual p/a reads and paid copies remain in every corresponding child ledger. All classifier
cells stay live with the selected arm's workspace. Every bound refers
to the same actual native circuit and its complete selected paths.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private def caseMaximum {α : Type} (combine : α → α → α) (values : Case → α) : α :=
  combine (values .leftInfinity) (combine (values .rightInfinity)
    (combine (combine (combine (values .vertical) (values .doubling)) (values .vertical))
      (values .generic)))

private lemma case_le_caseMaximum {α : Type} [Preorder α]
    (combine : α → α → α) (belowLeft : ∀ left right, left ≤ combine left right)
    (belowRight : ∀ left right, right ≤ combine left right) (values : Case → α)
    (selected : Case) : values selected ≤ caseMaximum combine values := by
  unfold caseMaximum
  cases selected
  · exact belowLeft _ _
  · exact (belowLeft _ _).trans (belowRight _ _)
  · exact (belowRight _ _).trans
      ((belowLeft _ _).trans ((belowRight _ _).trans (belowRight _ _)))
  · exact (belowRight _ _).trans
      ((belowLeft _ _).trans ((belowLeft _ _).trans
        ((belowRight _ _).trans (belowRight _ _))))
  · exact (belowRight _ _).trans ((belowRight _ _).trans (belowRight _ _))

/-- Independent native allowance of each actual complete-addition arm. -/
def additionArmEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : Case → ResourcePool model
  | .leftInfinity | .rightInfinity =>
      ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.nominalEncoding (.packEllipticCurvePoint width)))]
  | .vertical => ResourcePool.ofList (infinityTrace model width)
  | .doubling => doublingEnvelope model width
  | .generic => genericEnvelope model width

/-- Alternatives retain the native coordinate maximum of the actual dispatch tree. -/
def additionBranchEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  caseMaximum ResourcePool.max (additionArmEnvelope model width)

/-- Classifier events precede the actual complete arm allowance. -/
def additionEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList (classifierTrace model width) + additionBranchEnvelope model width

/-- Independent serial duration allowance of each actual arm. -/
def additionArmDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) :
    Case → Nat
  | .leftInfinity | .rightInfinity =>
      duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.nominalEncoding (.packEllipticCurvePoint width))))
  | .vertical => ((infinityTrace model width).map duration).sum
  | .doubling => doublingDepthLimit width duration
  | .generic => genericDepthLimit width duration

/-- Classifier durations precede the conditional arm maximum. -/
def additionDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  ((classifierTrace model width).map duration).sum +
    caseMaximum Nat.max (additionArmDepthLimit width duration)

/-- Each actual arm owns its complete lexical workspace. -/
def additionArmSpace (kind : ProblemKind) (width : Nat) : Case → SpacePool kind
  | .leftInfinity | .rightInfinity => 0
  | .vertical => ((infinityShapes width).map SpacePool.ofShape).sum
  | .doubling => ((doublingShapes width).map SpacePool.ofShape).sum +
      doublingActiveSpace kind width
  | .generic => ((genericShapes width).map SpacePool.ofShape).sum + genericActiveSpace kind width

/-- Only the selected arm's real lexical workspace is active. -/
def additionActiveSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  caseMaximum SpacePool.max (additionArmSpace kind width)

/-- Both full snapshots and all classifier cells coexist with the actual selected arm. -/
def additionScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((classifierShapes width).map SpacePool.ofShape).sum + additionActiveSpace kind width


private lemma additionArm_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (selected : Case) (path : (additionArm modulus curveA classifier output selected).Path) :
    (additionArm modulus curveA classifier output selected).resourcePool path ≤
      additionArmEnvelope model width selected := by
  cases selected
  · exact (congrArg ResourcePool.ofList (repackRawInto_eventTrace _ _ path)).le
  · exact (congrArg ResourcePool.ofList (repackRawInto_eventTrace _ _ path)).le
  · exact (infinityInto_resourcePool _ path).le
  · exact doublingInto_pool_le _ _ _ _ path
  · exact genericInto_pool_le _ _ _ _ path

private lemma additionDispatch_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (path : (dispatch classifier (additionArm modulus curveA classifier output)).Path) :
    (dispatch classifier (additionArm modulus curveA classifier output)).resourcePool path ≤
      additionBranchEnvelope model width := by
  obtain ⟨selected, armPath, trace, _, _⟩ := dispatch_selectedTrace classifier
    (additionArm modulus curveA classifier output) path
  exact (congrArg ResourcePool.ofList trace).le.trans
    ((additionArm_pool_le modulus curveA classifier output selected armPath).trans
      (case_le_caseMaximum ResourcePool.max ResourcePool.le_max_left ResourcePool.le_max_right
        (additionArmEnvelope model width) selected))

private lemma additionArm_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (selected : Case) (path : (additionArm modulus curveA classifier output selected).Path) :
    (additionArm modulus curveA classifier output selected).depth duration path ≤
      additionArmDepthLimit width duration selected := by
  cases selected
  all_goals first
    | exact (repackRawInto_depth _ _ duration path).le
    | exact (infinityInto_depth _ duration path).le
    | exact doublingInto_depth_le _ _ _ _ duration path
    | exact genericInto_depth_le _ _ _ _ duration path

private lemma additionDispatch_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (dispatch classifier (additionArm modulus curveA classifier output)).Path) :
    (dispatch classifier (additionArm modulus curveA classifier output)).depth duration path ≤
      caseMaximum Nat.max (additionArmDepthLimit width duration) := by
  obtain ⟨selected, armPath, _, dependencies, _⟩ := dispatch_selectedTrace classifier
    (additionArm modulus curveA classifier output) path
  exact (congrArg (DepthExpr.depthEval duration) dependencies).le.trans
    ((additionArm_depth_le modulus curveA classifier output duration selected armPath).trans
      (case_le_caseMaximum Nat.max Nat.le_max_left Nat.le_max_right
        (additionArmDepthLimit width duration) selected))

private lemma additionArm_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (selected : Case) (path : (additionArm modulus curveA classifier output selected).Path) :
    (additionArm modulus curveA classifier output selected).depth duration path =
      (((additionArm modulus curveA classifier output selected).eventTrace path).map duration).sum
        := by
  cases selected
  · exact (Nat.add_zero _).symm
  · exact (Nat.add_zero _).symm
  · exact (infinityInto_depth output duration path).trans
      (congrArg (fun events => (events.map duration).sum)
        (infinityInto_eventTrace output path).symm)
  · exact doublingInto_duration_eventTrace modulus curveA
      (classifierRead classifier.leftRaw)
      output duration path
  · exact genericInto_duration_eventTrace modulus (classifierRead classifier.leftRaw)
      (classifierRead classifier.rightRaw) output duration path

private lemma additionDispatch_duration_eventTrace
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (dispatch classifier (additionArm modulus curveA classifier output)).Path) :
    (dispatch classifier (additionArm modulus curveA classifier output)).depth duration path =
      (((dispatch classifier (additionArm modulus curveA classifier output)).eventTrace path).map
        duration).sum := by
  obtain ⟨selected, armPath, trace, dependencies, _⟩ := dispatch_selectedTrace classifier
    (additionArm modulus curveA classifier output) path
  exact (congrArg (DepthExpr.depthEval duration) dependencies).trans
    ((additionArm_duration_eventTrace modulus curveA classifier output duration selected
      armPath).trans
      (congrArg (fun events => (events.map duration).sum) trace.symm))

/-- The actual complete path retains the classifier and selected-arm accounting. -/
lemma addInto_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (addInto modulus curveA left right output).Path) :
    (addInto modulus curveA left right output).resourcePool path ≤ additionEnvelope model width :=
      by
  apply withCellsFrom_property (Transport.id ctx) (classifierShapes width)
    (fun cells _ transport _ =>
      .seq (classifierBody (transport.liftInput left) (transport.liftInput right)
        (classifierOfCells cells))
        (dispatch (classifierOfCells cells)
          (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
          (classifierOfCells cells) (transport.liftWrite output))))
    (fun _ code => ∀ selected, code.resourcePool selected ≤ additionEnvelope model width)
    (fun _ _ _ _ _ available => available) _ path
  intro inner cells _ transport _ selected
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (classifierBody_resourcePool _ _ _ selected.1).le
    (additionDispatch_pool_le _ _ _ _ selected.2)

/-- The actual complete path retains the classifier and selected-arm accounting. -/
lemma addInto_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (addInto modulus curveA left right output).Path) :
    (addInto modulus curveA left right output).depth duration path ≤ additionDepthLimit width
      duration := by
  apply withCellsFrom_property (Transport.id ctx) (classifierShapes width)
    (fun cells _ transport _ =>
      .seq (classifierBody (transport.liftInput left) (transport.liftInput right)
        (classifierOfCells cells))
        (dispatch (classifierOfCells cells)
          (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
          (classifierOfCells cells) (transport.liftWrite output))))
    (fun _ code => ∀ selected, code.depth duration selected ≤ additionDepthLimit width duration)
    (fun _ _ _ _ _ available => available) _ path
  intro inner cells _ transport _ selected
  exact Nat.add_le_add (classifierBody_depth _ _ _ duration selected.1).le
    (additionDispatch_depth_le _ _ _ _ duration selected.2)

/-- The actual complete path retains the classifier and selected-arm accounting. -/
lemma addInto_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (addInto modulus curveA left right output).Path) :
    (addInto modulus curveA left right output).depth duration path =
      (((addInto modulus curveA left right output).eventTrace path).map duration).sum := by
  apply withCellsFrom_property (Transport.id ctx) (classifierShapes width)
    (fun cells _ transport _ =>
      .seq (classifierBody (transport.liftInput left) (transport.liftInput right)
        (classifierOfCells cells))
        (dispatch (classifierOfCells cells)
          (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
          (classifierOfCells cells) (transport.liftWrite output))))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available) _ path
  intro inner cells _ transport _ selected
  have classifiedDepth :=
    (classifierBody_depth (transport.liftInput left) (transport.liftInput right)
    (classifierOfCells cells) duration selected.1).trans
      (congrArg (fun events => (events.map duration).sum)
        (classifierBody_eventTrace (transport.liftInput left) (transport.liftInput right)
          (classifierOfCells cells) selected.1).symm)
  change _ + _ = (List.map duration
    ((classifierBody (transport.liftInput left) (transport.liftInput right)
      (classifierOfCells cells)).eventTrace selected.1 ++
      (dispatch (classifierOfCells cells)
        (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
          (classifierOfCells cells) (transport.liftWrite output))).eventTrace
          selected.2)).sum
  rw [List.map_append, List.sum_append]
  exact congrArg₂ Nat.add classifiedDepth
    (additionDispatch_duration_eventTrace _ _ _ _ duration selected.2)

private lemma additionArm_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (selected : Case) (path : (additionArm modulus curveA classifier output selected).Path) :
    (additionArm modulus curveA classifier output selected).peakResidentSpace path ≤
      additionArmSpace model.kind width selected + ctx.residentSpace := by
  cases selected
  all_goals first
    | exact (repackRawInto_resident _ _ path).le.trans_eq (zero_add _).symm
    | exact infinityInto_resident _ path
    | exact doublingInto_resident_le _ _ _ _ path
    | exact genericInto_resident_le _ _ _ _ path

private lemma additionDispatch_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (path : (dispatch classifier (additionArm modulus curveA classifier output)).Path) :
    (dispatch classifier (additionArm modulus curveA classifier output)).peakResidentSpace path ≤
      additionActiveSpace model.kind width + ctx.residentSpace := by
  obtain ⟨selected, armPath, _, _, contexts⟩ := dispatch_selectedTrace classifier
    (additionArm modulus curveA classifier output) path
  exact (congrArg (Circuit.peak RuntimeCtx.residentSpace) contexts).le.trans
    ((additionArm_resident_le modulus curveA classifier output selected armPath).trans
      (add_le_add (case_le_caseMaximum SpacePool.max SpacePool.le_max_left SpacePool.le_max_right
        (additionArmSpace model.kind width) selected) le_rfl))

/-- All classifier cells coexist with the largest actual complete arm scope. -/
lemma addInto_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (addInto modulus curveA left right output).Path) :
    (addInto modulus curveA left right output).peakResidentSpace path ≤
      additionScratchSpace model.kind width + ctx.residentSpace :=
  withClassification_resident left right
    (fun classifier transport =>
      dispatch classifier (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
        classifier
        (transport.liftWrite output)))
    (additionActiveSpace model.kind width)
    (fun classifier transport selected =>
      additionDispatch_resident_le (transport.liftWrite modulus)
        (transport.liftInput curveA) classifier (transport.liftWrite output) selected) path

private lemma additionArm_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (selected : Case) (path : (additionArm modulus curveA classifier output selected).Path) :
    (additionArm modulus curveA classifier output selected).peakAuxiliarySpace path ≤
      additionArmSpace model.kind width selected + ctx.auxiliarySpace := by
  cases selected
  all_goals first
    | exact (repackRawInto_auxiliary _ _ path).le.trans_eq (zero_add _).symm
    | exact infinityInto_auxiliary _ path
    | exact doublingInto_auxiliary_le _ _ _ _ path
    | exact genericInto_auxiliary_le _ _ _ _ path

private lemma additionDispatch_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width))
    (path : (dispatch classifier (additionArm modulus curveA classifier output)).Path) :
    (dispatch classifier (additionArm modulus curveA classifier output)).peakAuxiliarySpace path ≤
      additionActiveSpace model.kind width + ctx.auxiliarySpace := by
  obtain ⟨selected, armPath, _, _, contexts⟩ := dispatch_selectedTrace classifier
    (additionArm modulus curveA classifier output) path
  exact (congrArg (Circuit.peak RuntimeCtx.auxiliarySpace) contexts).le.trans
    ((additionArm_auxiliary_le modulus curveA classifier output selected armPath).trans
      (add_le_add (case_le_caseMaximum SpacePool.max SpacePool.le_max_left SpacePool.le_max_right
        (additionArmSpace model.kind width) selected) le_rfl))

/-- All classifier cells coexist with the largest actual complete arm scope. -/
lemma addInto_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (addInto modulus curveA left right output).Path) :
    (addInto modulus curveA left right output).peakAuxiliarySpace path ≤
      additionScratchSpace model.kind width + ctx.auxiliarySpace :=
  withClassification_auxiliary left right
    (fun classifier transport =>
      dispatch classifier (additionArm (transport.liftWrite modulus) (transport.liftInput curveA)
        classifier
        (transport.liftWrite output)))
    (additionActiveSpace model.kind width)
    (fun classifier transport selected =>
      additionDispatch_auxiliary_le (transport.liftWrite modulus)
        (transport.liftInput curveA) classifier (transport.liftWrite output) selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
