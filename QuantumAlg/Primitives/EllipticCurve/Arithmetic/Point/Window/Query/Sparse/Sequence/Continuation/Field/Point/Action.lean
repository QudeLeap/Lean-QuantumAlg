/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Operator

/-! # Actual complete Point vectors on the original input and basis

Each value performs the original operator application in the full product
register. Six arbitrary query outcomes, both complete measured Call paths,
the actual Store and arbitrary Hidden/History and Reference are retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Inputs

private def namedPointReferenceAction
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (queries : (occurrence : Fin 6) → source.Outcome (services := services) occurrence)
    (firstSeed : Raw capacity) (firstNamed : Fin (Nat.pow 2 capacity))
    (secondSeed : Raw capacity) (secondNamed : Fin (Nat.pow 2 capacity))
    (initial : Raw capacity) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) := by
  exact @HilbertOperator.applyVec (ctx.register.prod Reference)
    (firstCompletePointWordOperator (services := services) physical source
      environment Reference original (queries 0, queries 1) firstSeed firstNamed (queries 2)
      secondSeed secondNamed (queries 3) (queries 4) (queries 5))
    (input_query_vector source Reference reference initial)

private def fullPointBasisAction
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (queries : (occurrence : Fin 6) → source.Outcome (services := services) occurrence)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (secondReset : Call.ResetOutcome (services := services) physical.frame)
    (basis : (ctx.register.prod Reference).Index) :
    HilbertVector (ctx.register.prod Reference) := by
  exact @HilbertOperator.applyVec (ctx.register.prod Reference)
    (fullPointWordOperatorCore (services := services) physical source
      environment Reference original (queries 0, queries 1) firstReset (queries 2)
      secondReset (queries 3) (queries 4) (queries 5))
    (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference))


/-- Equal matrices and equal input vectors transport the same concrete column. -/
private lemma point_apply_vector_transport {R : Register}
    {actual named : HilbertOperator R} {initial basis target : HilbertVector R}
    (operators : actual = named) (inputs : initial = basis)
    (column : HilbertOperator.applyVec named initial = target) :
    HilbertOperator.applyVec actual basis = target := by
  cases operators
  cases inputs
  exact column

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
