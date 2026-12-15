/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Complete
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Branch

/-! # Actual complete Point branch matrices

The actual retained operators read the original chronological Stores. The
complete two Call outcomes and all native outcomes remain in these identities.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs

/-- Compose three ordered factors after transporting the leading factor's argument. -/
private lemma associative_multiplication_at_store {Stored Factor : Type} [Semigroup Factor]
    {initial returned : Stored} {actualSquare query combined : Factor}
    (squareAt : Stored → Factor) (cleared : Factor)
    (square : actualSquare = squareAt initial) (sameStore : initial = returned)
    (middle : squareAt returned * query = combined) :
    actualSquare * (query * cleared) = combined * cleared := by
  cases sameStore
  rw [square, ← mul_assoc, middle]

/-- Compose the same three matrices using the proved original and returned Store equality. -/
private lemma point_multiplication_chain_at_store {Stored : Type} {R : Register}
    {initial returned : Stored}
    {actualSquare query combined : HilbertOperator R}
    (squareAt : Stored → HilbertOperator R) (cleared : HilbertOperator R)
    (square : actualSquare = squareAt initial) (sameStore : initial = returned)
    (middle : squareAt returned * query = combined) :
    actualSquare * (query * cleared) = combined * cleared := by
  exact associative_multiplication_at_store squareAt cleared square sameStore middle

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private lemma point_multiplication_record_store_full
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : (((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) :
    (pointMultiplicationRecord (services := services) physical source original outcome).1 =
      (thirdCompleteReturned (services := services) physical source
        (source.fullClearedRecord (services := services) physical original
          outcome.1.1.1 outcome.1.1.2) outcome.1.2 outcome.2.2.2.1.2).1 := by
  rcases outcome with ⟨⟨⟨paths, firstReset⟩, third⟩, unit1, unit2,
    ⟨unit3, secondReset⟩, unit4⟩
  cases unit1
  cases unit2
  cases unit3
  cases unit4
  exact point_multiplication_record_store (services := services) physical source original
    paths firstReset third secondReset

private lemma point_multiplication_operator_full
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : (((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) :
    pointMultiplicationOperator (services := services) physical source environment Reference
      original outcome =
      thirdCompleteCallAtStore (services := services) physical source environment Reference
        (source.fullClearedRecord (services := services) physical original
          outcome.1.1.1 outcome.1.1.2).1 outcome.1.2 outcome.2.2.2.1.2 *
      source.fullClearedOperator (services := services) physical environment Reference original
        outcome.1.1.1 outcome.1.1.2 := by
  rcases outcome with ⟨⟨⟨paths, firstReset⟩, third⟩, unit1, unit2,
    ⟨unit3, secondReset⟩, unit4⟩
  cases unit1
  cases unit2
  cases unit3
  cases unit4
  have middle := point_third_call_operator_at_store (services := services) physical source
    environment Reference
    (source.fullClearedRecord (services := services) physical original paths firstReset)
    third secondReset
  dsimp only [pointThirdCallOperator] at middle
  rw [point_enabled_square_operator_at_store,
    query_retained_record_store source params physical.within 2] at middle
  dsimp only [queryReturnedStore] at middle
  dsimp only [pointMultiplicationOperator, pointThirdOperator, Chain.Blocks.sequenceOperator,
    pointFirstRecord]
  let returned := pointThirdRecord (services := services) physical source original
    ((paths, firstReset), third)
  have square := point_enabled_square_operator_at_store (services := services) physical
    environment Reference returned secondReset
  have sameStore := point_third_record_store (services := services) physical source original
    paths firstReset third
  let squareAt (store : Store ctx) : HilbertOperator (ctx.register.prod Reference) :=
    pointEnabledSquareAtStore (services := services) physical environment Reference store
      secondReset
  let cleared := source.fullClearedOperator (services := services) physical environment Reference
    original paths firstReset
  exact point_multiplication_chain_at_store squareAt cleared square sameStore middle

private lemma point_complete_operator_full
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : ((((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) × ((source.Outcome (services := services) 3 × Unit) ×
          (source.Outcome (services := services) 4 ×
            (source.Outcome (services := services) 5 × Unit)))) :
    pointCompleteOperator (services := services) physical source environment Reference original
      outcome =
      fullPointWordOperatorCore (services := services) physical source environment Reference
        original outcome.1.1.1.1 outcome.1.1.1.2 outcome.1.1.2 outcome.1.2.2.2.1.2
        outcome.2.1.1 outcome.2.2.1 outcome.2.2.2.1 := by
  rcases outcome with ⟨firstOutcome, tailOutcome⟩
  have sameStore := point_multiplication_record_store_full (services := services)
    physical source original firstOutcome
  have tail := point_tail_operator_store_congr (services := services) physical source
    environment Reference
    (pointMultiplicationRecord (services := services) physical source original firstOutcome)
    (thirdCompleteReturned (services := services) physical source
      (source.fullClearedRecord (services := services) physical original
        firstOutcome.1.1.1 firstOutcome.1.1.2) firstOutcome.1.2
        firstOutcome.2.2.2.1.2) sameStore tailOutcome
  dsimp only [pointCompleteOperator, Chain.Blocks.sequenceOperator]
  rw [point_multiplication_operator_full, tail]
  rcases tailOutcome with ⟨⟨exceptional, unit1⟩, fourth, fifth, unit2⟩
  cases unit1
  cases unit2
  dsimp only [fullPointWordOperatorCore, pointTailOutcome]
  exact (Matrix.mul_assoc _ _ _).symm

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
