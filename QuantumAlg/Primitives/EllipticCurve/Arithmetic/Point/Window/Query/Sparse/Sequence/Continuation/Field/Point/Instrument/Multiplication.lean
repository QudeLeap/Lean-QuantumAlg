/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Third

/-! # Actual complete multiplication-suffix CQ composition

The suffix executes on the true complete first-prefix and third-query return.
The existing actual child laws are instantiated internally, retaining all
native and complete Call paths and every original conditional density block.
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

private def pointMultiplicationOperator
    (environment : (Call.Control.model services).Environment) {History : Type}
    (Reference : Register) (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : (((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    ((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2))
    (pointThirdRecord physical source)
    (pointThirdOperator (services := services) physical source environment)
    (enabledSquareCallOperator (services := services) physical environment)
    Reference original outcome

private def pointMultiplicationBlocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).seq
          (enabledSquareCallCode (services := services) physical)).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  pointRetainedKrausFiber
    (pointMultiplicationRecord (services := services) physical source)
    (pointMultiplicationOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)

section
variable (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : State ctx Reference (services.HiddenState × History))
  (result : Store ctx × (services.HiddenState ×
        (History × (((source.clearedDivisionCode physical (services := services)).seq
          (source.code params physical.within (services := services) 2)).seq
            (enabledSquareCallCode (services := services) physical)).Path)))

private lemma point_multiplication_code_blocks :
    (((((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical)).execute
          environment Reference state).block result).matrix =
      pointMultiplicationBlocks (services := services) physical source environment Reference
        state result := by
  have secondActual := @enabled_square_call_code_blocks params capacity ctx physical services
    environment
  dsimp only [Call.Control.model, ExecutionModel.kind] at secondActual
  have compose := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := ((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2)
    (SecondOutcome := Unit × (Unit × ((Unit ×
      Call.ResetOutcome (services := services) physical.frame) × Unit)))
    ((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2))
    (enabledSquareCallCode (services := services) physical)
    (pointThirdRecord physical source)
    (enabledSquareCallRecord (services := services) physical)
    (pointThirdOperator (services := services) physical source environment)
    (enabledSquareCallOperator (services := services) physical environment)
    environment
  have actual := compose
    (point_third_matrix_sum (services := services) physical source environment)
    secondActual Reference state result
  dsimp only [Call.Control.model, ExecutionModel.kind, ExecutionModel.HiddenState,
    ExecutionModel.classicalOracles, ExecutionModel.hiddenStateFintype] at actual ⊢
  with_reducible_and_instances
    refine actual.trans ?_
  unfold pointMultiplicationBlocks pointRetainedKrausFiber
  dsimp only [pointMultiplicationRecord, pointMultiplicationOperator]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

end

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
