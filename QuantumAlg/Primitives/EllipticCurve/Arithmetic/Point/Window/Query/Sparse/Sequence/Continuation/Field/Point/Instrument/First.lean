/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Record.Paths

/-! # Actual complete first-child retained matrix fibers

The finite data compute the complete two-coordinate Kraus sum. The actual
interpreter supplies its record and matrices; the original full Store,
persistent Hidden, incoming History and arbitrary Reference stay intact.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Inputs

/-- The complete original-record and outcome fibers compute an actual matrix. -/
private def pointRetainedKrausFiber
    {Original Outcome Label : Type} [Fintype Original] [Fintype Outcome] {R : Register}
    (record : Original → Outcome → Label) (operator : Original → Outcome → HilbertOperator R)
    (selected : Label) (blocks : Original → HilbertOperator R) : HilbertOperator R :=
  ∑ original, ∑ outcome,
    @ite (HilbertOperator R) (record original outcome = selected)
      (Classical.propDecidable _)
      (operator original outcome * blocks original * (operator original outcome).conjTranspose) 0


/-- The same complete fibers are independent of their proposition decision instances. -/
private lemma pointRetainedKrausFiber_apply_decision
    {Original Outcome Label : Type} [Fintype Original] [Fintype Outcome] {R : Register}
    (record : Original → Outcome → Label) (operator : Original → Outcome → HilbertOperator R)
    (selected : Label) (blocks : Original → HilbertOperator R)
    (decisions : ∀ original outcome, Decidable (record original outcome = selected)) :
    pointRetainedKrausFiber record operator selected blocks =
      ∑ original, ∑ outcome,
        @ite (HilbertOperator R) (record original outcome = selected) (decisions original outcome)
          (operator original outcome * blocks original *
            (operator original outcome).conjTranspose) 0 := by
  unfold pointRetainedKrausFiber
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private def pointFirstOperator
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : (source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  source.fullClearedOperator (services := services) physical environment Reference original
    outcome.1 outcome.2

private def pointFirstBlocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (source.clearedDivisionCode physical (services := services)).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  pointRetainedKrausFiber
    (pointFirstRecord (services := services) physical source)
    (pointFirstOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)

private lemma point_first_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (source.clearedDivisionCode physical (services := services)).Path))) :
    (((source.clearedDivisionCode physical (services := services)).execute
      environment Reference state).block result).matrix =
      pointFirstBlocks (services := services) physical source environment Reference state
        result := by
  refine (source.original_full_cleared_blocks (services := services)
    physical environment Reference state result).trans ?_
  unfold pointFirstBlocks pointRetainedKrausFiber
  apply Finset.sum_congr rfl
  intro original _
  symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro paths _
  apply Finset.sum_congr rfl
  intro reset _
  rw [Fintype.sum_unique]
  dsimp only [pointFirstRecord, pointFirstOperator]
  exact ite_decisions_irrel _ _ _ _

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
