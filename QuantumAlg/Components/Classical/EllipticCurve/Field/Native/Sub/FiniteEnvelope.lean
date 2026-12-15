/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Sub.Resources
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources

/-! # Width-only native event envelope for a loaded field subtraction -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native

open Execution ClassicalAlgorithms.Modular
open Modular.Reduce.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]

private lemma loaderTrace_pool_le (width : Nat) (bits : List Bool) :
    ResourcePool.ofList (ConstantWord.loaderTrace model width bits) ≤
      ResourcePool.scale bits.length (ConstantWord.bitEnvelope model width) := by
  induction bits with
  | nil => exact le_rfl
  | cons bit tail bound =>
      rw [List.length_cons, ResourcePool.scale_succ]
      change ResourcePool.ofList
        (([ConstantWord.shiftEvent model width] ++
          (if bit then [ConstantWord.incrementEvent model width] else [])) ++
          ConstantWord.loaderTrace model width tail) ≤ _
      rw [ResourcePool.ofList_append]
      apply add_le_add _ bound
      cases bit
      · exact le_add_of_nonneg_right
          (zero_le : (0 : ResourcePool model) ≤
            ResourcePool.singleton (ConstantWord.incrementEvent model width))
      · exact le_rfl

private def loadedSubtractionResize (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model) (.wordResize width
      (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model) (.wordResize width
      (width + 1)))]

private def loadedSubtractionFlags (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model) (.addCarry (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model) (.subBorrow (width + 1)))]

/-- Both exact loader sites pay a shift and may pay an increment at every loaded bit. -/
def loadedSubtractionEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  (ResourcePool.ofList (loadedSubtractionResize model width) +
    (ConstantWord.envelope model (width + 1) +
      ResourcePool.ofList (loadedSubtractionFlags model width))) +
    (ConstantWord.envelope model (width + 1) +
      ResourcePool.ofList (reductionEvents model (width + 1) width))

/-- The exact selected field-subtraction trace obeys the width-only native event envelope. -/
lemma subtractionTrace_pool_le_width {width : Nat} (spec : ModulusSpec width) :
    ResourcePool.ofList (subtractionTrace model spec) ≤ loadedSubtractionEnvelope model width := by
  let bits := List.ofFn (ConstantWord.constantBits (width + 1) spec.modulus)
  have length : bits.length = width + 1 := List.length_ofFn
  have loader : ResourcePool.ofList (ConstantWord.loaderTrace model (width + 1) bits) ≤
      ConstantWord.envelope model (width + 1) := by
    simpa only [length, ConstantWord.envelope] using loaderTrace_pool_le (model := model) _ bits
  change ResourcePool.ofList
    ((loadedSubtractionResize model width ++
      ConstantWord.loaderTrace model (width + 1) bits ++
      loadedSubtractionFlags model width) ++
        (ConstantWord.loaderTrace model (width + 1) bits ++
          reductionEvents model (width + 1) width)) ≤ _
  simp only [ResourcePool.ofList_append, loadedSubtractionEnvelope]
  refine add_le_add ?_ (add_le_add loader le_rfl)
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add loader le_rfl)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native
