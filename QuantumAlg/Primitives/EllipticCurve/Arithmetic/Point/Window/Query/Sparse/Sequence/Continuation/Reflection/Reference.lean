/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# Exact reference columns for the original four native reflection instructions

The actual sequence remains Enable, Normal.inverse, Reflection, Enable.
Its four Unit paths and separate event ledgers remain in the accepted
record and CQ owners. The reachable-column proof checks the actual
work words at the point of use.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution

private lemma reference_pair_columns {Local Reference : Register}
    (first second : UnitaryOperator Local)
    (initial middle final : HilbertVector (Local.prod Reference))
    (firstColumn : HilbertOperator.applyVec
      (UnitaryOperator.prodTensor first (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) initial = middle)
    (secondColumn : HilbertOperator.applyVec
      (UnitaryOperator.prodTensor second (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) middle = final) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (second * first) (1 : UnitaryOperator Reference) :
        HilbertOperator (Local.prod Reference)) initial = final := by
  have paired := HilbertOperator.applyVec_two_exact firstColumn secondColumn
  have combined := congrArg
    (fun operator : UnitaryOperator (Local.prod Reference) =>
      HilbertOperator.applyVec (operator : HilbertOperator (Local.prod Reference)) initial)
    (Circuit.reference_product (Local := Local) (Reference := Reference) second first)
  exact combined.symm.trans paired

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The complete actual four-instruction finite label calculation, without changing any Code. -/
def controlledReflectionStep (state : Raw capacity) : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (Reflection.Sparse.step params physical.within (Chain.Normal.step capacity
      (Enable.step capacity physical.stream physical.width physical.widthBound state)))

/-- Only operator association is exposed; all four actual native instructions remain distinct. -/
lemma controlledReflectionOperator_product {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (store : Store ctx) :
    controlledReflectionOperator (services := services) physical environment store =
      (((physical.nativeOperator (services := services)
        (Enable.program capacity physical.stream physical.width physical.widthBound)
        environment store) *
        (Reflection.Sparse.native params physical.within physical).matrix environment.quantum) *
        (physical.nativeOperator (services := services) (Chain.Normal.inverseProgram capacity)
          environment store)) *
        (physical.nativeOperator (services := services)
          (Enable.program capacity physical.stream physical.width physical.widthBound)
          environment store) := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
