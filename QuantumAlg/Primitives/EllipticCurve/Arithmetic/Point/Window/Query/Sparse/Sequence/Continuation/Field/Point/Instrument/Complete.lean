/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Retained

/-! # Actual complete Point CQ on every original retained fiber

The original tail executes on the true complete multiplication return.
Every native and measured path, all original records and all matrix cross
terms remain in these full fibers. Child laws are instantiated internally.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Inputs

attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private def pointCompleteOperator
    (environment : (Call.Control.model services).Environment) {History : Type}
    (Reference : Register) (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : ((((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) × ((source.Outcome (services := services) 3 × Unit) ×
          (source.Outcome (services := services) 4 ×
            (source.Outcome (services := services) 5 × Unit)))) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical))
    (pointMultiplicationRecord physical source)
    (pointMultiplicationOperator (services := services) physical source environment)
    (pointTailOperator (services := services) physical source environment)
    Reference original outcome

private def pointCompleteBlocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).seq
          (enabledSquareCallCode (services := services) physical)).seq
            (pointTailCode (services := services) physical source)).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  pointRetainedKrausFiber
    (pointCompleteRecord (services := services) physical source)
    (pointCompleteOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)

private lemma point_complete_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).seq
          (enabledSquareCallCode (services := services) physical)).seq
            (pointTailCode (services := services) physical source)).Path))) :
    ((((((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical)).seq
          (pointTailCode (services := services) physical source)).execute
            environment Reference state).block result).matrix =
      pointCompleteBlocks (services := services) physical source environment Reference
        state result := by
  have secondActual := @point_tail_code_blocks params capacity ctx physical source services
    environment
  have firstActual := @point_multiplication_matrix_sum params capacity ctx physical source
    services environment
  dsimp only [Call.Control.model, ExecutionModel.kind] at firstActual secondActual
  have compose := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := (((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit))))
    (SecondOutcome := (source.Outcome (services := services) 3 × Unit) ×
      (source.Outcome (services := services) 4 ×
        (source.Outcome (services := services) 5 × Unit)))
    (((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical))
    (pointTailCode (services := services) physical source)
    (pointMultiplicationRecord physical source)
    (pointTailRecord (services := services) physical source)
    (pointMultiplicationOperator (services := services) physical source environment)
    (pointTailOperator (services := services) physical source environment)
    environment
  dsimp only [Call.Control.model, ExecutionModel.kind] at compose
  have withFirst := compose firstActual
  have actual := withFirst secondActual Reference state result
  with_reducible_and_instances
    refine actual.trans ?_
  unfold pointCompleteBlocks pointRetainedKrausFiber
  dsimp only [pointCompleteRecord, pointCompleteOperator]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
