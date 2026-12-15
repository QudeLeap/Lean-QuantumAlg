/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.FiniteWidthAllowances
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Resources

/-! # Width-only native event allowances for all original point-addition alternatives -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native

open Execution ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular
open Field.Native
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]

private def affineWidthStage (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : Fin 9 → ResourcePool model :=
  let product := multiplicationWidthAllowance model width
  let subtraction := loadedSubtractionEnvelope model width
  ![coefficientWidthAllowance model width, product, product, subtraction, subtraction, subtraction,
    product, subtraction, ResourcePool.ofList
      [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.nominalEncoding (.packEllipticCurvePoint width)))]]

private def affineWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ∑ stage, affineWidthStage model width stage

private lemma affine_le_width {width : Nat} (spec : ModulusSpec width) :
    affineEnvelope model spec ≤ affineWidthAllowance model width := by
  unfold affineEnvelope affineWidthAllowance
  apply Finset.sum_le_sum
  intro stage _
  fin_cases stage <;> first
    | exact coefficientEnvelope_le_width spec
    | exact multiplicationTrace_le_width spec
    | exact subtractionTrace_pool_le_width spec
    | exact le_rfl

private def doublingWidthStage (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : Fin 7 → ResourcePool model :=
  let addition := additionWidthAllowance model width
  ![multiplicationWidthAllowance model width, addition, addition, ConstantWord.envelope model width,
    addition, addition, affineWidthAllowance model width]

private def doublingWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ∑ stage, doublingWidthStage model width stage

private lemma doubling_le_width {width : Nat} (spec : CurveSpec width) :
    doublingEnvelope model spec ≤ doublingWidthAllowance model width := by
  have loader : ResourcePool.ofList (doublingLoaderTrace model spec) ≤
      ConstantWord.envelope model width :=
    Field.Native.measuredLoader_pool_le width (doublingCurveAWord spec).toNat
  unfold doublingEnvelope doublingWidthAllowance
  apply Finset.sum_le_sum
  intro stage _
  fin_cases stage <;> first
    | exact multiplicationTrace_le_width spec.field
    | exact additionTrace_le_width spec.field
    | exact loader
    | exact affine_le_width spec.field

private def armWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : Case → ResourcePool model
  | .leftInfinity | .rightInfinity =>
      ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.nominalEncoding (.packEllipticCurvePoint width)))]
  | .vertical => ResourcePool.ofList (infinityTrace model width)
  | .doubling => doublingWidthAllowance model width
  | .generic => loadedSubtractionEnvelope model width +
      (loadedSubtractionEnvelope model width + affineWidthAllowance model width)

private lemma arm_le_width {width : Nat} (spec : CurveSpec width) (selected : Case) :
    additionArmEnvelope model spec selected ≤ armWidthAllowance model width selected := by
  cases selected
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact doubling_le_width spec
  · unfold additionArmEnvelope armWidthAllowance genericEnvelope
    exact add_le_add (subtractionTrace_pool_le_width spec.field)
      (add_le_add (subtractionTrace_pool_le_width spec.field) (affine_le_width spec.field))

omit [BitWord.Selected model] in
private lemma pool_max_mono {left right leftUpper rightUpper : ResourcePool model}
    (leftBound : left ≤ leftUpper) (rightBound : right ≤ rightUpper) :
    ResourcePool.max left right ≤ ResourcePool.max leftUpper rightUpper :=
  ResourcePool.max_le (leftBound.trans (ResourcePool.le_max_left _ _))
    (rightBound.trans (ResourcePool.le_max_right _ _))

/-- The actual classifier and all original alternatives retain their separate native labels. -/
def additionWidthEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList (classifierTrace model width) +
    caseMaximum ResourcePool.max (armWidthAllowance model width)

/-- The actual complete native addition fits the independent width-only alternative envelope. -/
lemma additionEnvelope_le_width {width : Nat} (spec : CurveSpec width) :
    additionEnvelope model spec ≤ additionWidthEnvelope model width := by
  unfold additionEnvelope additionWidthEnvelope additionBranchEnvelope caseMaximum
  apply add_le_add le_rfl
  let bounded := arm_le_width (model := model) spec
  exact pool_max_mono (bounded .leftInfinity)
    (pool_max_mono (bounded .rightInfinity)
      (pool_max_mono (pool_max_mono (pool_max_mono (bounded .vertical) (bounded .doubling))
        (bounded .vertical)) (bounded .generic)))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native
