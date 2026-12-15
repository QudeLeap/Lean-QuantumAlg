/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Specialization
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Semantics

/-!
# Fixed-curve point values as a stored-parameter specialization

The finite point-value functions with stored parameters agree with the
fixed-curve functions when the coefficient word is the curve's encoding.
The Store read/write theorem transports that equality through the incoming
modulus and coefficient reads, including aliased input and output cells.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution

noncomputable section

variable {width : Nat}

private lemma additionCaseValue_eq_original
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width) (selected : Case)
    (left right : CShape.Value (PointShape width)) :
    additionCaseValue curve.field (Add.Native.doublingCurveAWord curve) selected left right =
      Add.Native.additionCaseValue curve selected left right := by
  cases selected with
  | leftInfinity => rfl
  | rightInfinity => rfl
  | vertical => rfl
  | doubling =>
      exact doublingOutputValue_eq_original curve
        (CShape.unpackEllipticCurvePoint width left)
  | generic => rfl

/-- The curve coefficient encoding gives the fixed-curve finite point value. -/
lemma additionOutputValue_eq_original
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (left right : CShape.Value (PointShape width)) :
    additionOutputValue curve.field (Add.Native.doublingCurveAWord curve) left right =
      Add.Native.additionOutputValue curve left right :=
  additionCaseValue_eq_original curve (classifyValues left right) left right

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Incoming modulus and coefficient reads determine the sole point-result write. -/
lemma addIntoStep_store_original (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) (hidden : model.HiddenState)
    (actualModulus : (store.read (classifierRead modulus)).toNat = curve.field.modulus)
    (actualA : store.read curveA = Add.Native.doublingCurveAWord curve) :
    (addIntoStep (model := model) (environment := environment) curve.field modulus curveA left
      right output (store, hidden)).1.1 =
        store.write output (Add.Native.additionOutputValue curve (store.read left)
          (store.read right)) := by
  rw [addIntoStep_store (model := model) (environment := environment) curve.field modulus curveA
    left right output store hidden actualModulus, actualA, additionOutputValue_eq_original curve]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
