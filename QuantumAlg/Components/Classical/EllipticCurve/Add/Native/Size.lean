/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Complete static size of the original affine addition arms -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma affineInto_size (spec : ModulusSpec width)
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    (affineInto (model := model) spec leftX rightX leftY numerator denominator output).size =
      48 * width + 301 := by
  unfold affineInto
  refine (withCells_size ctx (affineShapes width) _ (48 * width + 292) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    rw [affineBody, Circuit.forRange_size]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change 10 + ((Field.Native.coefficientIntoWord (model := model) spec _ _).size +
      ((Field.Native.mulIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.mulIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.subIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.subIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.subIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.mulIntoWord (model := model) spec _ _ _).size +
      ((Field.Native.subIntoWord (model := model) spec _ _ _).size + (1 + 0))))))))) = _
    simp only [Field.Native.coefficientIntoWord_size, Field.Native.mulIntoWord_size,
      Field.Native.subIntoWord_size]
    omega
  · simp only [affineShapes, List.length_cons, List.length_nil]
    omega

private lemma genericInto_size (spec : ModulusSpec width)
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (genericInto (model := model) spec left right output).size = 64 * width + 369 := by
  unfold genericInto
  refine (withCells_size ctx (genericShapes width) _ (64 * width + 367) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    change 1 + (Field.Native.subIntoWord (model := model) spec _ _ _).size +
      (1 + (Field.Native.subIntoWord (model := model) spec _ _ _).size +
        (affineInto (model := model) spec _ _ _ _ _ _).size) = _
    simp only [Field.Native.subIntoWord_size, affineInto_size]
    omega
  · simp only [genericShapes, List.length_cons, List.length_nil]
    omega

private lemma doublingInto_size (spec : CurveSpec width)
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (doublingInto (model := model) spec point output).size = 72 * width + 418 := by
  unfold doublingInto
  refine (withCells_size ctx (doublingShapes width) _ (72 * width + 412) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    have literal : (ConstantWord.circuit (model := model) (doublingScratch cells).a
        (doublingCurveAWord spec).toNat).size = 4 * width + 1 :=
      ConstantWord.constantWord_size _ _
    rw [doublingBody, Circuit.forRange_size]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change 8 + ((Field.Native.mulIntoWord (model := model) spec.field _ _ _).size +
      ((Field.Native.addIntoWord (model := model) spec.field _ _ _).size +
      ((Field.Native.addIntoWord (model := model) spec.field _ _ _).size +
      ((ConstantWord.circuit (model := model) (doublingScratch cells).a
        (doublingCurveAWord spec).toNat).size +
      ((Field.Native.addIntoWord (model := model) spec.field _ _ _).size +
      ((Field.Native.addIntoWord (model := model) spec.field _ _ _).size +
      ((affineInto (model := model) spec.field _ _ _ _ _ _).size + 0))))))) = _
    simp only [Field.Native.mulIntoWord_size, Field.Native.addIntoWord_size, literal,
      affineInto_size]
    omega
  · simp only [doublingShapes, List.length_cons, List.length_nil]
    omega

/-- Charge every stored alternative of complete addition, including both vertical arms. -/
lemma addInto_size (spec : CurveSpec width) (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (addInto (model := model) spec left right output).size = 136 * width + 824 := by
  unfold addInto withClassification
  refine (withCells_size ctx (classifierShapes width) _ (136 * width + 818) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    change 1 + 11 + (1 + 1 + (1 + 1 + (1 + (1 + (1 + 6 +
      (doublingInto (model := model) spec _ _).size) + 6) +
      (genericInto (model := model) spec.field _ _ _).size))) = _
    simp only [doublingInto_size, genericInto_size]
    omega
  · simp only [classifierShapes, List.length_cons, List.length_nil]
    omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native
