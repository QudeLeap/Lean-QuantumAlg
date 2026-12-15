/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Record

/-! # Actual third-query and complete enabled-square matrices

The original complete Call and each native matrix read the true retained
query Store. Independent Store interfaces are applied before matrix
association; no prepared-state or child-execution certificate is supplied.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private lemma point_native_retained_store
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : Unit) :
    (nativeRetainedRecord (services := services) physical program original outcome).1 =
      original.1 := by
  rfl

private def pointEnabledSquareAtStore
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (store : Store ctx)
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) := by
  let square : HilbertOperator (ctx.register.prod Reference) :=
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (services := services) (SubtractSquare.program physical)
        environment store) (1 : UnitaryOperator Reference) :
          HilbertOperator (ctx.register.prod Reference))
  let enable : HilbertOperator (ctx.register.prod Reference) :=
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (services := services)
        (Enable.program capacity physical.stream physical.width physical.widthBound)
        environment store) (1 : UnitaryOperator Reference) :
          HilbertOperator (ctx.register.prod Reference))
  let pair := HMul.hMul
    (α := HilbertOperator (ctx.register.prod Reference))
    (β := HilbertOperator (ctx.register.prod Reference))
    (γ := HilbertOperator (ctx.register.prod Reference)) square enable
  exact HMul.hMul
    (α := HilbertOperator (ctx.register.prod Reference))
    (β := HilbertOperator (ctx.register.prod Reference))
    (γ := HilbertOperator (ctx.register.prod Reference))
    (Call.Sparse.Multiplication.normalClearCallAtStore (services := services)
      physical environment Reference store reset) pair

private lemma point_enabled_square_operator_at_store
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    enabledSquareCallOperator (services := services) physical environment Reference original
      ((), ((), (((), reset), ()))) =
      pointEnabledSquareAtStore (services := services) physical environment Reference
        original.1 reset := by
  dsimp only [enabledSquareCallOperator, squareCallOperator, Chain.Blocks.sequenceOperator]
  rw [Call.Sparse.Multiplication.normal_clear_operator_original,
    Call.Sparse.Multiplication.sparse_multiplication_normal_clear_at_store]
  simp only [nativeRetainedOperator, point_native_retained_store]
  dsimp only [pointEnabledSquareAtStore]
  exact Matrix.mul_assoc _ _ _

private def pointThirdCallOperator
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (third : source.Outcome (services := services) 2)
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) := by
  let actual := enabledSquareCallOperator (services := services) physical environment Reference
    (Instrument.retainedRecord (services := services)
      (source.record params physical.within (services := services) 2) original third)
    ((), ((), (((), reset), ())))
  let query := source.operator params physical.within (services := services) 2
    environment Reference original.1 third
  exact HMul.hMul
    (α := HilbertOperator (ctx.register.prod Reference))
    (β := HilbertOperator (ctx.register.prod Reference))
    (γ := HilbertOperator (ctx.register.prod Reference)) actual query

private lemma point_third_call_operator_at_store
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (third : source.Outcome (services := services) 2)
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    pointThirdCallOperator (services := services) physical source environment Reference
        original third reset =
      thirdCompleteCallAtStore (services := services) physical source environment Reference
        original.1 third reset := by
  dsimp only [pointThirdCallOperator]
  rw [point_enabled_square_operator_at_store,
    query_retained_record_store source params physical.within 2 original third]
  dsimp only [pointEnabledSquareAtStore, thirdCompleteCallAtStore,
    thirdEnableSquareOperator, queryReturnedStore]
  exact Matrix.mul_assoc _ _ _

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
