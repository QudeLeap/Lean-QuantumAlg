/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Column

/-! # The actual two operators return the cleared label with its original measured phase -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma measured_column_of_same_native_digit {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active)
    (Reference : Register) (observed : Store ctx) (measured : Bits active)
    (point : HilbertOperator (ctx.register.prod Reference))
    (input successor output : (ctx.register.prod Reference).Index) (weight : ℂ)
    (digit : Bits active)
    (pointColumn : PointColumnAction point input successor weight)
    (actualDigit : (bankCoordinates ports.wires ports.qubits successor.1).1 = digit)
    (cleared : clearMeasuredDigit ports Reference successor = output) :
    PointColumnAction (sourceWindowKraus ports Reference observed measured * point) input output
      (weight * measuredWindowScalar ports observed measured digit) := by
  have measuredColumn := measured_point_column_of_action ports Reference observed measured
    point input successor weight pointColumn
  unfold MeasuredPointColumn at measuredColumn
  dsimp only at measuredColumn
  rw [actualDigit, cleared] at measuredColumn
  unfold PointColumnAction
  rw [HilbertOperator.mul_applyVec]
  exact measuredColumn

private lemma move_operator_column_scope {Outer Inner : Register}
    (scope : Outer = Inner) (operator : HilbertOperator Inner)
    (source target : Outer.Index) (weight : ℂ)
    (action : PointColumnAction operator
      (cast (congrArg Register.Index scope) source)
      (cast (congrArg Register.Index scope) target) weight) :
    PointColumnAction (cast (congrArg HilbertOperator scope.symm) operator) source target
      weight := by
  cases scope
  exact action

private lemma point_column_compose {R : Register} (first last : HilbertOperator R)
    (source middle target : R.Index) (firstWeight lastWeight : ℂ)
    (firstColumn : PointColumnAction first source middle firstWeight)
    (lastColumn : PointColumnAction last middle target lastWeight) :
    PointColumnAction (last * first) source target (firstWeight * lastWeight) := by
  unfold PointColumnAction at firstColumn lastColumn ⊢
  rw [HilbertOperator.mul_applyVec, firstColumn, HilbertOperator.applyVec_smul,
    lastColumn, smul_smul]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
