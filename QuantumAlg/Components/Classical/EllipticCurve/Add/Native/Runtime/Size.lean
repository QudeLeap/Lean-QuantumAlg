/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Static size of complete classical point addition with runtime parameters

Every stored alternative contributes, including both appearances of the
infinity arm. The classifier, arithmetic scopes, raw coefficient engine and
all their sequence nodes are counted. Field width remains in native operand
types and labels; the bounded Euclidean iteration stores one body.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Modular.NativePower Field.Native.Shared

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma multiply_size (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (scopedMultiply (model := model) left right modulus output).size = 7 := rfl

private lemma repack_size (input : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (repackRawInto (model := model) input output).size = 1 := rfl

private lemma infinity_size (output : CWriteRef ctx (PointShape width)) :
    (infinityInto (model := model) output).size = 6 := rfl

private lemma classifier_size (left right : CInputRef ctx (PointShape width))
    (classifier : Classifier ctx width) :
    (classifierBody (model := model) left right classifier).size = 11 := rfl

/-- The nine-stage tail includes all internal arithmetic syntax and its final identity. -/
lemma runtimeAffineBody_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    (affineBody (model := model) modulus leftX rightX leftY numerator denominator
      scratch output).size = 211 := by
  change 1 + (coefficientIntoWord (model := model) _ _ _).size +
    (1 + (scopedMultiply (model := model) _ _ _ _).size +
    (1 + (scopedMultiply (model := model) _ _ _ _).size +
    (1 + (subIntoWord (model := model) _ _ _ _).size +
    (1 + (subIntoWord (model := model) _ _ _ _).size +
    (1 + (subIntoWord (model := model) _ _ _ _).size +
    (1 + (scopedMultiply (model := model) _ _ _ _).size +
    (1 + (subIntoWord (model := model) _ _ _ _).size +
    (1 + (repackRawInto (model := model) _ _).size + 1)))))))) = _
  simp only [sharedCoefficientIntoWord_size, multiply_size, sharedSubIntoWord_size, repack_size]

/-- All nine persistent affine cells count in addition to the complete stored body. -/
lemma runtimeAffineInto_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    (affineInto (model := model) modulus leftX rightX leftY numerator denominator output).size =
      220 := by
  exact withCells_size ctx (affineShapes width)
    (fun cells _ transport _ => affineBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput leftX) (transport.liftInput rightX) (transport.liftInput leftY)
      (transport.liftInput numerator) (transport.liftInput denominator) (affineScratch cells)
      (transport.liftWrite output))
    211 (fun cells _ transport _ => runtimeAffineBody_size (transport.liftWrite modulus)
      (transport.liftInput leftX) (transport.liftInput rightX) (transport.liftInput leftY)
      (transport.liftInput numerator) (transport.liftInput denominator) (affineScratch cells)
      (transport.liftWrite output))

/-- Two stored subtractions precede the complete affine program. -/
lemma runtimeGenericBody_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    (genericBody (model := model) modulus leftX leftY rightX rightY numerator denominator
      output).size = 258 := by
  change 1 + (subIntoWord (model := model) _ _ _ _).size +
    (1 + (subIntoWord (model := model) _ _ _ _).size +
      (affineInto (model := model) _ _ _ _ _ _ _).size) = _
  rw [sharedSubIntoWord_size, sharedSubIntoWord_size, runtimeAffineInto_size]

/-- The two prefix words remain explicit syntax around the generic arithmetic body. -/
lemma runtimeGenericInto_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (genericInto (model := model) modulus left right output).size = 260 := by
  exact withCells_size ctx (genericShapes width)
    (fun cells _ transport _ => genericBody (model := model) (transport.liftWrite modulus)
      (.first (.second (transport.liftInput left)))
      (.second (.second (transport.liftInput left)))
      (.first (.second (transport.liftInput right)))
      (.second (.second (transport.liftInput right)))
      cells.tail.head.ref cells.head.ref (transport.liftWrite output))
    258 (fun cells _ transport _ => runtimeGenericBody_size (transport.liftWrite modulus)
      (.first (.second (transport.liftInput left)))
      (.second (.second (transport.liftInput left)))
      (.first (.second (transport.liftInput right)))
      (.second (.second (transport.liftInput right)))
      cells.tail.head.ref cells.head.ref (transport.liftWrite output))

/-- The seven stored stages include the real coefficient copy and all four additions. -/
lemma runtimeDoublingBody_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    (doublingBody (model := model) modulus curveA pointX pointY scratch output).size = 296 := by
  change 1 + (scopedMultiply (model := model) _ _ _ _).size +
    (1 + (addIntoWord (model := model) _ _ _ _).size +
    (1 + (addIntoWord (model := model) _ _ _ _).size +
    (1 + 1 + (1 + (addIntoWord (model := model) _ _ _ _).size +
    (1 + (addIntoWord (model := model) _ _ _ _).size +
    (1 + (affineInto (model := model) _ _ _ _ _ _ _).size + 1)))))) = _
  simp only [multiply_size, sharedAddIntoWord_size, runtimeAffineInto_size]

/-- All six persistent doubling words count around the full arithmetic body. -/
lemma runtimeDoublingInto_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    (doublingInto (model := model) modulus curveA point output).size = 302 := by
  exact withCells_size ctx (doublingShapes width)
    (fun cells _ transport _ => doublingBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput curveA) (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point))) (doublingScratch cells)
      (transport.liftWrite output))
    296 (fun cells _ transport _ => runtimeDoublingBody_size (transport.liftWrite modulus)
      (transport.liftInput curveA) (.first (.second (transport.liftInput point)))
      (.second (.second (transport.liftInput point))) (doublingScratch cells)
      (transport.liftWrite output))

private lemma dispatch_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width)) :
    (dispatch classifier (additionArm (model := model) modulus curveA classifier output)).size =
      581 := by
  change 1 + (repackRawInto (model := model) _ _).size +
    (1 + (repackRawInto (model := model) _ _).size +
    (1 + (1 + (1 + (infinityInto (model := model) _).size +
      (doublingInto (model := model) _ _ _ _).size) +
      (infinityInto (model := model) _).size) +
      (genericInto (model := model) _ _ _ _).size)) = _
  simp only [repack_size, infinity_size, runtimeDoublingInto_size, runtimeGenericInto_size]

/-- The complete stored point program counts the classifier and every actual alternative. -/
lemma runtimeAddInto_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width)) :
    (addInto (model := model) modulus curveA left right output).size = 599 := by
  exact withCells_size ctx (classifierShapes width)
    (fun cells _ transport _ =>
      (classifierBody (model := model) (transport.liftInput left) (transport.liftInput right)
        (classifierOfCells cells)).seq
          (dispatch (classifierOfCells cells) (additionArm (transport.liftWrite modulus)
            (transport.liftInput curveA) (classifierOfCells cells) (transport.liftWrite output))))
    593 (fun cells _ transport _ => by
      change 1 + (classifierBody (model := model) _ _ _).size +
        (dispatch _ (additionArm (model := model) _ _ _ _)).size = 593
      rw [classifier_size, dispatch_size])

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
