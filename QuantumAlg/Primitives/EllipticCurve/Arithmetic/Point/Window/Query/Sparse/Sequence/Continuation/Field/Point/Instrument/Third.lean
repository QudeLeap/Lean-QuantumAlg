/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.First

/-! # Actual first-prefix and third-query CQ composition

Both real interpreter laws are instantiated inside this proof. The returned
data contain every original record and every original query/Call outcome.
No caller supplies a child-execution or prepared-state certificate.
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

private def pointThirdOperator
    (environment : (Call.Control.model services).Environment) {History : Type}
    (Reference : Register) (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : ((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (source.clearedDivisionCode physical (services := services))
    (pointFirstRecord physical source)
    (fun {nextHistory} nextReference entry paths =>
      source.fullClearedOperator (services := services) (History := nextHistory)
        physical environment nextReference entry paths.1 paths.2)
    (fun {_nextHistory} nextReference entry third =>
      source.operator params physical.within (services := services) 2
        environment nextReference entry.1 third)
    Reference original outcome

private def pointThirdBlocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  pointRetainedKrausFiber
    (pointThirdRecord (services := services) physical source)
    (pointThirdOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)

private lemma point_third_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).Path))) :
    ((((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).execute
        environment Reference state).block result).matrix =
      pointThirdBlocks (services := services) physical source environment Reference state
        result := by
  let compose := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := (source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame)
    (SecondOutcome := source.Outcome (services := services) 2)
    (source.clearedDivisionCode physical (services := services))
    (source.code params physical.within (services := services) 2)
    (pointFirstRecord physical source)
    (Instrument.retainedRecord (services := services)
      (source.record params physical.within (services := services) 2))
    (fun {nextHistory} nextReference entry paths =>
      source.fullClearedOperator (services := services) (History := nextHistory)
        physical environment nextReference entry paths.1 paths.2)
    (fun {_nextHistory} nextReference entry third =>
      source.operator params physical.within (services := services) 2
        environment nextReference entry.1 third)
    environment
  let withFirst := compose (by
    intro nextReference nextHistory nextFinite nextState nextResult
    refine (point_first_code_blocks (services := services) physical source
      environment nextReference nextState nextResult).trans ?_
    unfold pointFirstBlocks
    exact pointRetainedKrausFiber_apply_decision
      (R := ctx.register.prod nextReference)
      (pointFirstRecord (services := services) physical source)
      (pointFirstOperator (services := services) physical source environment nextReference)
      nextResult (fun original => (nextState.block original).matrix)
      (fun _ _ => inferInstance))
  let complete := withFirst (source.one_blocks params physical.within 2 environment)
  have applied := @complete Reference History historyFinite state result
  refine applied.trans ?_
  unfold pointThirdBlocks
  exact (pointRetainedKrausFiber_apply_decision (R := ctx.register.prod Reference)
    (pointThirdRecord (services := services) physical source)
    (pointThirdOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)
    (fun _ _ => inferInstance)).symm

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
