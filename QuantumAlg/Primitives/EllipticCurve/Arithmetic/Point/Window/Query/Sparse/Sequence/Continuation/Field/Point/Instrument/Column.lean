/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Vector

/-! # Actual complete Point branch vectors

The actual retained branch acts by the original complete numerical operator.
Every query, both complete Call outcomes and all native Unit coordinates remain.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private lemma point_complete_basis_action
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : ((((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) × ((source.Outcome (services := services) 3 × Unit) ×
          (source.Outcome (services := services) 4 ×
            (source.Outcome (services := services) 5 × Unit))))
    (basis : (ctx.register.prod Reference).Index) :
    HilbertOperator.applyVec
      (pointCompleteOperator (services := services) physical source environment Reference
        original outcome)
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      fullPointBasisAction (services := services) physical source environment Reference original
        (Source.packSixQueries (fun index => source.Outcome (services := services) index)
          outcome.1.1.1.1.1 outcome.1.1.1.1.2 outcome.1.1.2
          outcome.2.1.1 outcome.2.2.1 outcome.2.2.2.1)
        outcome.1.1.1.2 outcome.1.2.2.2.1.2 basis := by
  have operators := @point_complete_operator_full params capacity ctx physical source services
    environment Reference History original outcome
  have vector := congrArg (fun operator : HilbertOperator (ctx.register.prod Reference) =>
    HilbertOperator.applyVec operator
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference))) operators
  unfold fullPointBasisAction
  exact vector

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
