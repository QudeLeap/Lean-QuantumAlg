/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Record.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail.Returned

/-! # Equality of the returned stores used by the chronological point operators -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private lemma point_third_record_store {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2) :
    (pointThirdRecord physical source original ((paths, firstReset), third)).1 =
      (source.record params physical.within (services := services) 2
        (source.fullClearedRecord (services := services) physical original paths firstReset).1
        third).1 := by
  rfl

private lemma point_normal_clear_returned_store_congr
    {H K : Type}
    (left : Prod (Store ctx) (Prod services.HiddenState H))
    (right : Prod (Store ctx) (Prod services.HiddenState K))
    (same : left.1 = right.1)
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    (Call.Sparse.Multiplication.normalClearCallReturned
      (services := services) physical left reset).1 =
      (Call.Sparse.Multiplication.normalClearCallReturned
        (services := services) physical right reset).1 := by
  rcases left with ⟨leftStore, leftHidden, leftHistory⟩
  rcases right with ⟨rightStore, rightHidden, rightHistory⟩
  dsimp only at same
  subst rightStore
  rfl

/-- This is the actual composed record's Store projection, not an execution state. -/
private def pointMultiplicationStore {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2)
    (secondReset : Call.ResetOutcome (services := services) physical.frame) : Store ctx := by
  exact (pointMultiplicationRecord physical source original
    (((paths, firstReset), third), ((), ((), (((), secondReset), ()))))).1

/-- The original full first return feeds the actual third-query and complete second Call. -/
private def pointCompleteReturnedStore {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2)
    (secondReset : Call.ResetOutcome (services := services) physical.frame) : Store ctx := by
  exact (thirdCompleteReturned (services := services) physical source
    (source.fullClearedRecord (services := services) physical original paths firstReset)
    third secondReset).1

private lemma point_multiplication_record_store {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2)
    (secondReset : Call.ResetOutcome (services := services) physical.frame) :
    pointMultiplicationStore (services := services) physical source original paths
      firstReset third secondReset =
      pointCompleteReturnedStore (services := services) physical source original paths
        firstReset third secondReset := by
  unfold pointMultiplicationStore pointCompleteReturnedStore
  let first := source.fullClearedRecord (services := services)
    physical original paths firstReset
  let joined := pointThirdRecord (services := services)
    physical source original ((paths, firstReset), third)
  let square := thirdSquareOriginal (services := services)
    physical source first third
  have aligned : joined.1 = square.1 :=
    (point_third_record_store (services := services)
      physical source original paths firstReset third).trans
      (thirdSquareOriginal_store (services := services)
        physical source first third).symm
  change
    (enabledSquareCallRecord (services := services) physical joined
      ((), ((), (((), secondReset), ())))).1 =
      (Call.Sparse.Multiplication.normalClearCallReturned
        (services := services) physical square secondReset).1
  exact
    (point_enabled_square_record_store physical joined secondReset).trans
      (point_normal_clear_returned_store_congr physical
        joined square aligned secondReset)

private lemma point_tail_operator_store_congr
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {H K : Type} (left : Prod (Store ctx) (Prod services.HiddenState H))
    (right : Prod (Store ctx) (Prod services.HiddenState K)) (same : left.1 = right.1)
    (outcome : (source.Outcome (services := services) 3 × Unit) ×
      (source.Outcome (services := services) 4 ×
        (source.Outcome (services := services) 5 × Unit))) :
    pointTailOperator (services := services) physical source environment Reference left outcome =
      pointTailOperator (services := services) physical source environment Reference right
        outcome := by
  rcases left with ⟨leftStore, leftHidden, leftHistory⟩
  rcases right with ⟨rightStore, rightHidden, rightHistory⟩
  dsimp only at same
  subst rightStore
  rfl

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
