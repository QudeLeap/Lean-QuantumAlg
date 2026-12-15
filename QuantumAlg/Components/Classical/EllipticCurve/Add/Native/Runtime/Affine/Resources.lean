/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Repack
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Space
import all QuantumAlg.Components.Classical.Modular.NativePower.Multiply.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Bounds
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources

/-!
# Actual stored-modulus resources of the common affine tail

The nine chronological children read the same actual stored modulus: one
coefficient computation, three full-product reductions, four subtractions and
one nominal adapter. Every native event and complete lexical workspace stays
charged. The bounds depend only on operand widths and the supplied event durations.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Field.Native.Shared Modular.NativePower
open scoped BigOperators

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Distinct native allowances in their actual chronological positions. -/
def affineStageEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : Fin 9 → ResourcePool model :=
  let product := multiplyEnvelope model width
  let subtraction := ResourcePool.ofList (subTrace model width)
  ![sharedCoefficientEnvelope model width, product, product, subtraction, subtraction,
    subtraction, product, subtraction,
    ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.nominalEncoding (.packEllipticCurvePoint width)))]]

/-- The nine distinct allowances are added, with every real stored-word operation
  counted. -/
def affineEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ∑ index, affineStageEnvelope model width index

/-- Stage duration allowances retain each actual stored-word operation. -/
def affineStageDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) :
    Fin 9 → Nat :=
  let product := ((multiplyEvents model width).map duration).sum
  let subtraction := ((subTrace model width).map duration).sum
  ![sharedCoefficientDepthLimit width duration, product, product, subtraction, subtraction,
    subtraction, product, subtraction,
    duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.nominalEncoding (.packEllipticCurvePoint width))))]

/-- The serial dependency allowance adds the nine actual calls. -/
def affineDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  ∑ index, affineStageDepthLimit width duration index

/-- Only one of the arithmetic scopes is active at a time. -/
def affineActiveSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (((Field.Native.coefficientShapes width).map SpacePool.ofShape).sum +
    Field.Native.coefficientActiveSpace kind width)
    (SpacePool.max (additionalSpace kind width)
      (sharedSubScratchSpace kind width))

/-- The largest active scope has a width-only classical-bit ceiling. -/
lemma affineActiveSpace_classicalBits_le (kind : ProblemKind) (width : Nat) :
    affineActiveSpace kind width .classicalBits ≤
      9 * ((width + 1) * (2 * (width + 1) + 1) + 3) + 8 * width + 9 := by
  change max (Field.Native.coefficientWorkspace kind width .classicalBits)
    (max (additionalSpace kind width .classicalBits)
      (sharedSubScratchSpace kind width .classicalBits)) ≤ _
  refine max_le (Field.Native.coefficientWorkspace_classicalBits_le_quadratic kind width)
    (max_le ?_ ?_)
  · change 5 * width + 1 ≤ _
    omega
  · rw [sharedSubScratchSpace_classicalBits]
    omega

private lemma affinePersistent_classicalBits (kind : ProblemKind) (width : Nat) :
    ((affineShapes width).map (SpacePool.ofShape (kind := kind))).sum .classicalBits =
      8 * width + 1 := by
  simp [affineShapes, SpacePool.ofShape, CShape.bitWidth]
  omega

section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

private lemma affineStage_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (index : Fin 9)
    (path : (affineStage modulus leftX rightX leftY numerator denominator scratch output
      index).Path) :
    (affineStage modulus leftX rightX leftY numerator denominator scratch output index).resourcePool
      path ≤
      affineStageEnvelope model width index := by
  revert path
  fin_cases index <;> intro path
  all_goals first
    | exact sharedCoefficientIntoWord_pool_le _ _ _ path
    | exact (nativePower_scopedMultiply_pool _ _ _ _ path).le
    | exact (sharedSubIntoWord_resourcePool _ _ _ _ path).le
    | exact (congrArg ResourcePool.ofList (repackRawInto_eventTrace _ _ path)).le

private lemma affineBody_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (affineBody modulus leftX rightX leftY numerator denominator scratch output).Path) :
    (affineBody modulus leftX rightX leftY numerator denominator scratch output).resourcePool path ≤
      affineEnvelope model width :=
  Circuit.forRange_pool_le_sum 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output)
    (affineStageEnvelope model width)
    (affineStage_pool_le modulus leftX rightX leftY numerator denominator scratch output) path

private lemma affineStage_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (index : Fin 9)
    (path : (affineStage modulus leftX rightX leftY numerator denominator scratch output
      index).Path) :
    (affineStage modulus leftX rightX leftY numerator denominator scratch output index).depth
      duration path ≤
      affineStageDepthLimit width duration index := by
  revert path
  fin_cases index <;> intro path
  all_goals first
    | exact sharedCoefficientIntoWord_depth_le _ _ _ duration path
    | exact (nativePower_scopedMultiply_durationDepth _ _ _ _ duration path).le
    | exact (sharedSubIntoWord_durationDepth _ _ _ _ duration path).le
    | exact (repackRawInto_depth _ _ duration path).le

private lemma affineBody_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (affineBody modulus leftX rightX leftY numerator denominator scratch output).Path) :
    (affineBody modulus leftX rightX leftY numerator denominator scratch output).depth duration
      path ≤
      affineDepthLimit width duration :=
  Circuit.forRange_depth_le_sum 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output)
    duration (affineStageDepthLimit width duration)
    (affineStage_depth_le modulus leftX rightX leftY numerator denominator scratch output
      duration) path

private lemma affineStage_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (index : Fin 9)
    (path : (affineStage modulus leftX rightX leftY numerator denominator scratch output
      index).Path) :
    (affineStage modulus leftX rightX leftY numerator denominator scratch output index).depth
      duration path =
      ((((affineStage modulus leftX rightX leftY numerator denominator scratch output
          index).eventTrace
        path).map duration).sum) := by
  revert path
  fin_cases index <;> intro path
  all_goals first
    | exact sharedCoefficientIntoWord_duration_eventTrace _ _ _ duration path
    | exact (nativePower_scopedMultiply_durationDepth _ _ _ _ duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (nativePower_scopedMultiply_eventTrace _ _ _ _ path).symm)
    | exact (sharedSubIntoWord_durationDepth _ _ _ _ duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (sharedSubIntoWord_eventTrace _ _ _ _ path).symm)
    | exact (Nat.add_zero _).symm

private lemma affineBody_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (affineBody modulus leftX rightX leftY numerator denominator scratch output).Path) :
    (affineBody modulus leftX rightX leftY numerator denominator scratch output).depth duration
      path =
      ((((affineBody modulus leftX rightX leftY numerator denominator scratch output).eventTrace
        path).map duration).sum) :=
  Circuit.forRange_duration_eventTrace 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output) duration
    (affineStage_duration_eventTrace modulus leftX rightX leftY numerator denominator scratch output
      duration) path

/-- The actual nine-call native ledger satisfies the sum of component allowances. -/
lemma affineInto_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).resourcePool path ≤
      affineEnvelope model width := by
  exact withCellsFrom_property (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.resourcePool selected ≤ affineEnvelope model width)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => affineBody_pool_le _ _ _ _ _ _ _ _ selected) path

/-- Every actual path satisfies the serial duration allowance. -/
lemma affineInto_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).depth duration path ≤
      affineDepthLimit width duration := by
  exact withCellsFrom_property (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected ≤ affineDepthLimit width duration)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected => affineBody_depth_le _ _ _ _ _ _ _ _ duration selected) path

/-- Actual selected durations equal the same complete native event trace. -/
lemma affineInto_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).depth duration path =
      (((affineInto modulus leftX rightX leftY numerator denominator output).eventTrace path).map
        duration).sum := by
  exact withCellsFrom_property (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      affineBody_duration_eventTrace _ _ _ _ _ _ _ _ duration selected) path

private lemma affineBody_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (affineBody modulus leftX rightX leftY numerator denominator scratch output).Path) :
    (affineBody modulus leftX rightX leftY numerator denominator scratch output).peakResidentSpace
      path ≤
      affineActiveSpace model.kind width + ctx.residentSpace := by
  refine Circuit.forRange_resident_le 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output)
    (affineActiveSpace model.kind width + ctx.residentSpace) le_add_self ?_ path
  intro index selected
  revert selected
  fin_cases index <;> intro selected
  all_goals first
    | exact (sharedCoefficientIntoWord_resident_le _ _ _ selected).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    | exact (nativePower_scopedMultiply_resident _ _ _ _ selected).le.trans
        (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (sharedSubIntoWord_resident _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (repackRawInto_resident _ _ selected).le.trans le_add_self

/-- All persistent tail cells coexist with the largest active arithmetic scope. -/
lemma affineInto_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).peakResidentSpace
      path ≤
      ((affineShapes width).map SpacePool.ofShape).sum + affineActiveSpace model.kind width +
        ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
    (affineActiveSpace model.kind width)
    (fun cells _ transport _ selected => affineBody_resident_le _ _ _ _ _ _ _ _ selected) path

private lemma affineBody_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width))
    (path : (affineBody modulus leftX rightX leftY numerator denominator scratch output).Path) :
    (affineBody modulus leftX rightX leftY numerator denominator scratch output).peakAuxiliarySpace
      path ≤
      affineActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine Circuit.forRange_auxiliary_le 9
    (affineStage modulus leftX rightX leftY numerator denominator scratch output)
    (affineActiveSpace model.kind width + ctx.auxiliarySpace) le_add_self ?_ path
  intro index selected
  revert selected
  fin_cases index <;> intro selected
  all_goals first
    | exact (sharedCoefficientIntoWord_auxiliary_le _ _ _ selected).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    | exact (nativePower_scopedMultiply_auxiliary _ _ _ _ selected).le.trans
        (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (sharedSubIntoWord_auxiliary _ _ _ _ selected).trans
        (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
    | exact (repackRawInto_auxiliary _ _ selected).le.trans le_add_self

/-- All persistent tail cells coexist with the largest active arithmetic scope. -/
lemma affineInto_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).peakAuxiliarySpace
      path ≤
      ((affineShapes width).map SpacePool.ofShape).sum + affineActiveSpace model.kind width +
        ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (affineShapes width)
    (fun cells _ transport _ => affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output))
    (affineActiveSpace model.kind width)
    (fun cells _ transport _ selected => affineBody_auxiliary_le _ _ _ _ _ _ _ _ selected) path

/-- Eight arithmetic words and the tag coexist with the full active arithmetic workspace. -/
lemma affineInto_resident_classicalBits_le
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (affineInto modulus leftX rightX leftY numerator denominator output).Path) :
    (affineInto modulus leftX rightX leftY numerator denominator output).peakResidentSpace path
        .classicalBits ≤
      9 * ((width + 1) * (2 * (width + 1) + 1) + 3) + 16 * width + 10 +
        ctx.residentSpace .classicalBits := by
  have actual := affineInto_resident_le modulus leftX rightX leftY numerator denominator output
    path .classicalBits
  have active := affineActiveSpace_classicalBits_le model.kind width
  have persistent := affinePersistent_classicalBits model.kind width
  change _ ≤ ((affineShapes width).map SpacePool.ofShape).sum .classicalBits +
    affineActiveSpace model.kind width .classicalBits + ctx.residentSpace .classicalBits at actual
  omega

end

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
