/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Bounds

/-!
# Actual stored-p and stored-a resources of classical doubling

The actual square, four shared field additions and one stored-a copy
precede the complete affine tail. Every stage retains its own serial allowance.
The six persistent prefix words coexist with the largest actual nested scope.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Field.Native.Shared Modular.NativePower
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The real stored coefficient is copied by exactly one paid native operation. -/
def doublingCopyTrace (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model) (.wordUnary .copy width))]

/-- Native allowances in the seven actual chronological positions. -/
def doublingStageEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) :
    Fin 7 → ResourcePool model :=
  let addition := ResourcePool.ofList (addTrace model width)
  ![multiplyEnvelope model width, addition, addition,
    ResourcePool.ofList (doublingCopyTrace model width), addition, addition,
    affineEnvelope model width]

/-- Each multiplication, addition, stored-word copy and tail is charged exactly once. -/
def doublingEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ∑ index, doublingStageEnvelope model width index

/-- Native-duration allowances in their seven actual chronological positions. -/
def doublingStageDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) :
    Fin 7 → Nat :=
  let addition := ((addTrace model width).map duration).sum
  ![((multiplyEvents model width).map duration).sum, addition, addition,
    ((doublingCopyTrace model width).map duration).sum, addition, addition,
    affineDepthLimit width duration]

/-- The serial allowance retains every real stored-word copy duration. -/
def doublingDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  ∑ index, doublingStageDepthLimit width duration index

/-- Prefix arithmetic and the complete affine tail occupy successive actual scopes. -/
def doublingActiveSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (additionalSpace kind width)
    (SpacePool.max (sharedAddScratchSpace kind width)
      (((affineShapes width).map SpacePool.ofShape).sum + affineActiveSpace kind width))

private lemma doublingStage_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 7)
    (path : (doublingStage modulus curveA pointX pointY scratch output index).Path) :
    (doublingStage modulus curveA pointX pointY scratch output index).resourcePool
      path ≤
      doublingStageEnvelope model width index := by
  revert path
  fin_cases index <;> intro path
  · exact (nativePower_scopedMultiply_pool _ _ _ _ path).le
  · exact (sharedAddIntoWord_resourcePool _ _ _ _ path).le
  · exact (sharedAddIntoWord_resourcePool _ _ _ _ path).le
  · exact (congrArg ResourcePool.ofList
      (BitWord.bitWord_instruction_eventTrace (execution := model)
        (.wordUnary .copy width ctx curveA scratch.a) path)).le
  · exact (sharedAddIntoWord_resourcePool _ _ _ _ path).le
  · exact (sharedAddIntoWord_resourcePool _ _ _ _ path).le
  · exact affineInto_pool_le _ _ _ _ _ _ _ path

private lemma doublingBody_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (doublingBody modulus curveA pointX pointY scratch output).Path) :
    (doublingBody modulus curveA pointX pointY scratch output).resourcePool path ≤
      doublingEnvelope model width :=
  Circuit.forRange_pool_le_sum 7
    (doublingStage modulus curveA pointX pointY scratch output)
    (doublingStageEnvelope model width)
    (doublingStage_pool_le modulus curveA pointX pointY scratch output) path

private lemma doublingStage_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (index : Fin 7)
    (path : (doublingStage modulus curveA pointX pointY scratch output index).Path) :
    (doublingStage modulus curveA pointX pointY scratch output index).depth
      duration path ≤
      doublingStageDepthLimit width duration index := by
  revert path
  fin_cases index <;> intro path
  · exact (nativePower_scopedMultiply_durationDepth _ _ _ _ duration path).le
  · exact (sharedAddIntoWord_durationDepth _ _ _ _ duration path).le
  · exact (sharedAddIntoWord_durationDepth _ _ _ _ duration path).le
  · exact (BitWord.bitWord_instruction_depth (execution := model)
      (.wordUnary .copy width ctx curveA scratch.a) duration path).le
  · exact (sharedAddIntoWord_durationDepth _ _ _ _ duration path).le
  · exact (sharedAddIntoWord_durationDepth _ _ _ _ duration path).le
  · exact affineInto_depth_le _ _ _ _ _ _ _ duration path

private lemma doublingBody_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (doublingBody modulus curveA pointX pointY scratch output).Path) :
    (doublingBody modulus curveA pointX pointY scratch output).depth duration path ≤
      doublingDepthLimit width duration :=
  Circuit.forRange_depth_le_sum 7
    (doublingStage modulus curveA pointX pointY scratch output)
    duration (doublingStageDepthLimit width duration)
    (doublingStage_depth_le modulus curveA pointX pointY scratch output
      duration) path

private lemma doublingStage_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width +
  1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (index : Fin 7)
    (path : (doublingStage modulus curveA pointX pointY scratch output index).Path) :
    (doublingStage modulus curveA pointX pointY scratch output index).depth
      duration path =
      ((((doublingStage modulus curveA pointX pointY scratch output
          index).eventTrace
        path).map duration).sum) := by
  revert path
  fin_cases index <;> intro path
  all_goals first
    | exact (nativePower_scopedMultiply_durationDepth _ _ _ _ duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (nativePower_scopedMultiply_eventTrace _ _ _ _ path).symm)
    | exact (sharedAddIntoWord_durationDepth _ _ _ _ duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (sharedAddIntoWord_eventTrace _ _ _ _ path).symm)
    | exact (BitWord.bitWord_instruction_depth (execution := model)
        (.wordUnary .copy width ctx curveA scratch.a) duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (BitWord.bitWord_instruction_eventTrace (execution := model)
            (.wordUnary .copy width ctx curveA scratch.a) path).symm)
    | exact affineInto_duration_eventTrace _ _ _ _ _ _ _ duration path

private lemma doublingBody_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (doublingBody modulus curveA pointX pointY scratch output).Path) :
    (doublingBody modulus curveA pointX pointY scratch output).depth duration path =
      ((((doublingBody modulus curveA pointX pointY scratch output).eventTrace
        path).map duration).sum) :=
  Circuit.forRange_duration_eventTrace 7
    (doublingStage modulus curveA pointX pointY scratch output) duration
    (doublingStage_duration_eventTrace modulus curveA pointX pointY scratch output
      duration) path

/-- The actual seven-call native ledger satisfies the distinct-stage allowance. -/
lemma doublingInto_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (doublingInto modulus curveA point output).Path) :
    (doublingInto modulus curveA point output).resourcePool path ≤
      doublingEnvelope model width := by
  exact withCellsFrom_property (Transport.id ctx) (doublingShapes width)
    (fun cells _ transport _ => doublingBody (transport.liftWrite modulus) (transport.liftInput
      curveA)
      (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point)))
      (doublingScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.resourcePool selected ≤ doublingEnvelope model width)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => doublingBody_pool_le _ _ _ _ _ _ selected) path

/-- Every actual path satisfies the serial duration allowance. -/
lemma doublingInto_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (doublingInto modulus curveA point output).Path) :
    (doublingInto modulus curveA point output).depth duration path ≤
      doublingDepthLimit width duration := by
  exact withCellsFrom_property (Transport.id ctx) (doublingShapes width)
    (fun cells _ transport _ => doublingBody (transport.liftWrite modulus) (transport.liftInput
      curveA)
      (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point)))
      (doublingScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected ≤ doublingDepthLimit width duration)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => doublingBody_depth_le _ _ _ _ _ _ duration selected) path

/-- Actual selected durations equal the same complete native event trace. -/
lemma doublingInto_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (doublingInto modulus curveA point output).Path) :
    (doublingInto modulus curveA point output).depth duration path =
      (((doublingInto modulus curveA point output).eventTrace path).map
        duration).sum := by
  exact withCellsFrom_property (Transport.id ctx) (doublingShapes width)
    (fun cells _ transport _ => doublingBody (transport.liftWrite modulus) (transport.liftInput
      curveA)
      (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point)))
      (doublingScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      doublingBody_duration_eventTrace _ _ _ _ _ _ duration selected) path

private lemma doublingBody_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (doublingBody modulus curveA pointX pointY scratch output).Path) :
    (doublingBody modulus curveA pointX pointY scratch output).peakResidentSpace
      path ≤
      doublingActiveSpace model.kind width + ctx.residentSpace := by
  refine Circuit.forRange_resident_le 7
    (doublingStage modulus curveA pointX pointY scratch output)
    (doublingActiveSpace model.kind width + ctx.residentSpace) le_add_self ?_ path
  intro index selected
  revert selected
  fin_cases index <;> intro selected
  all_goals first
    | exact (nativePower_scopedMultiply_resident _ _ _ _ selected).le.trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    | exact (sharedAddIntoWord_resident _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (affineInto_resident_le _ _ _ _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (Circuit.peakResidentSpace_classical _ selected).le.trans le_add_self

/-- All six persistent prefix cells coexist with the largest active arithmetic scope. -/
lemma doublingInto_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (doublingInto modulus curveA point output).Path) :
    (doublingInto modulus curveA point output).peakResidentSpace
      path ≤
      ((doublingShapes width).map SpacePool.ofShape).sum + doublingActiveSpace model.kind width +
        ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (doublingShapes width)
    (fun cells _ transport _ => doublingBody (transport.liftWrite modulus) (transport.liftInput
      curveA)
      (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point)))
      (doublingScratch cells) (transport.liftWrite output))
    (doublingActiveSpace model.kind width)
    (fun cells _ transport _ selected => doublingBody_resident_le _ _ _ _ _ _ selected) path

private lemma doublingBody_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (doublingBody modulus curveA pointX pointY scratch output).Path) :
    (doublingBody modulus curveA pointX pointY scratch output).peakAuxiliarySpace
      path ≤
      doublingActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine Circuit.forRange_auxiliary_le 7
    (doublingStage modulus curveA pointX pointY scratch output)
    (doublingActiveSpace model.kind width + ctx.auxiliarySpace) le_add_self ?_ path
  intro index selected
  revert selected
  fin_cases index <;> intro selected
  all_goals first
    | exact (nativePower_scopedMultiply_auxiliary _ _ _ _ selected).le.trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    | exact (sharedAddIntoWord_auxiliary _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (affineInto_auxiliary_le _ _ _ _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (Circuit.peakAuxiliarySpace_classical _ selected).le.trans le_add_self

/-- All six persistent prefix cells coexist with the largest active arithmetic scope. -/
lemma doublingInto_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (doublingInto modulus curveA point output).Path) :
    (doublingInto modulus curveA point output).peakAuxiliarySpace
      path ≤
      ((doublingShapes width).map SpacePool.ofShape).sum + doublingActiveSpace model.kind width +
        ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (doublingShapes width)
    (fun cells _ transport _ => doublingBody (transport.liftWrite modulus) (transport.liftInput
      curveA)
      (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point)))
      (doublingScratch cells) (transport.liftWrite output))
    (doublingActiveSpace model.kind width)
    (fun cells _ transport _ selected => doublingBody_auxiliary_le _ _ _ _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
