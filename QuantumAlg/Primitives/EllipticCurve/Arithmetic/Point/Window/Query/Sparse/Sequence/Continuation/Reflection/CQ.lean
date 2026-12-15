/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Util.Logic.Ite

/-!
# The actual exceptional query and right-associated reflection group

The existing measured query keeps its complete outcome. Its real returned
Store supplies the four original native instructions and their complete
right-associated Unit paths. The independent operator family is computed
from these same records and physical operators on the full original bank.
No caller provides an execution or cleanup certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution
open scoped BigOperators
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The actual group record keeps all four native Unit fields beside the full old history. -/
def controlledReflectionRetainedRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History)) (_outcome : Unit) :
    Store ctx × (services.HiddenState ×
      (History × (controlledReflectionCode (services := services) physical).Path)) :=
  Instrument.retainedRecord (services := services)
    (fun store (_ : Unit) => controlledReflectionRecord (services := services) physical store)
    original ()

/-- The actual complete group operator is tensored with the unchanged original Reference. -/
def controlledReflectionRetainedOperator
    (environment : (Call.Control.model services).Environment) {History : Type}
    (Reference : Register) (original : Store ctx × (services.HiddenState × History))
    (_outcome : Unit) : HilbertOperator (ctx.register.prod Reference) :=
  UnitaryOperator.prodTensor
    (controlledReflectionOperator (services := services) physical environment original.1)
    (1 : UnitaryOperator Reference)

/-- The complete native group has the original full Store/Hidden/History/Reference blocks. -/
lemma controlled_reflection_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (controlledReflectionCode (services := services) physical).Path))) :
    (((controlledReflectionCode (services := services) physical).execute environment
      Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Unit,
        if controlledReflectionRetainedRecord (services := services) physical
            original outcome = result then
          controlledReflectionRetainedOperator (services := services) physical environment
              Reference original outcome * (state.block original).matrix *
            (controlledReflectionRetainedOperator (services := services) physical environment
              Reference original outcome).conjTranspose
        else 0 := by
  have executed := controlledReflection_hasRecord (services := services) physical environment
    Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at executed
  have actual := congrArg
    (fun output : State ctx Reference (services.HiddenState ×
        (History × (controlledReflectionCode (services := services) physical).Path)) =>
      (output.block result).matrix) executed
  refine actual.trans ?_
  simp only [Fintype.sum_unique]
  rw [ExecutionState.mapClassical_block_matrix]
  dsimp only [controlledReflectionRetainedRecord, controlledReflectionRetainedOperator,
    Instrument.retainedRecord]
  apply Finset.sum_congr rfl
  intro original _
  refine ite_congr_with_decisions
    (Carrier := HilbertOperator (ctx.register.prod Reference)) _ _ _ _ _ _ ?_
  simp only [ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_matrix]

variable (input : Inputs capacity ctx)

/-- This is the same actual exceptional query and the four original native instructions. -/
def fourthGroupCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.code params physical.within (services := services) 3).seq
    (controlledReflectionCode (services := services) physical)

/-- The query and all four native paths survive the existing chronological reassociation. -/
def fourthGroupRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 3 × Unit) :
    Store ctx × (services.HiddenState ×
      (History × (fourthGroupCode (services := services) physical input).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (FirstOutcome := input.Outcome (services := services) 3) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 3)
    (controlledReflectionCode (services := services) physical)
    (Instrument.retainedRecord (services := services)
      (input.record params physical.within (services := services) 3))
    (controlledReflectionRetainedRecord (services := services) physical) original outcome

/-- The complete native operator reads the actual query return before composing its matrix. -/
def fourthGroupOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 3 × Unit) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (FirstOutcome := input.Outcome (services := services) 3) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 3)
    (Instrument.retainedRecord (services := services)
      (input.record params physical.within (services := services) 3))
    (fun {_ : Type} reference original path =>
      input.operator params physical.within (services := services) 3 environment
        reference original.1 path)
    (controlledReflectionRetainedOperator (services := services) physical environment)
    Reference original outcome

/-- Every actual exceptional query outcome keeps the real native records and complete blocks. -/
lemma fourth_group_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (fourthGroupCode (services := services) physical input).Path))) :
    (((fourthGroupCode (services := services) physical input).execute environment
      Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : input.Outcome (services := services) 3 × Unit,
          if fourthGroupRecord (services := services) physical input original outcome = result then
            fourthGroupOperator (services := services) physical input environment
                Reference original outcome * (state.block original).matrix *
              (fourthGroupOperator (services := services) physical input environment
                Reference original outcome).conjTranspose
          else 0 := by
  dsimp only [fourthGroupCode, fourthGroupRecord, fourthGroupOperator,
    Call.Control.model, ExecutionModel.kind]
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := input.Outcome (services := services) 3) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 3)
    (controlledReflectionCode (services := services) physical)
    (Instrument.retainedRecord (services := services)
      (input.record params physical.within (services := services) 3))
    (controlledReflectionRetainedRecord (services := services) physical)
    (fun {_ : Type} reference original path =>
      input.operator params physical.within (services := services) 3 environment
        reference original.1 path)
    (controlledReflectionRetainedOperator (services := services) physical environment) environment
  have queryLaw := input.one_blocks params physical.within (services := services) 3 environment
  have groupLaw := controlled_reflection_code_blocks (services := services) physical environment
  let firstBound := combine (by
    intro reference history finite source returned
    refine (queryLaw reference source returned).trans ?_
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    exact ite_decisions_irrel _ _ _ _)
  have complete := firstBound groupLaw
  have applied := @complete Reference History historyFinite state result
  dsimp only [Call.Control.model, ExecutionModel.kind] at applied
  exact applied

end
end Query.Sparse.Inputs

namespace Query.Sparse.Source.WindowProgramData
noncomputable section

/-- The original fourth point-program child has this exact query/native-group AST. -/
lemma fourthReflectionCode_actual {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} :
    data.fourthReflectionCode (services := services) =
      Inputs.fourthGroupCode (services := services) data.physical data.source := rfl

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
