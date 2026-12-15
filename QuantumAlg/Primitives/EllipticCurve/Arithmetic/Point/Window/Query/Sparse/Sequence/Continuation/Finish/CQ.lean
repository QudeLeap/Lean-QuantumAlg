/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint
import all QuantumAlg.Util.Logic.Ite

/-!
# Both actual final paid queries and the original native reverse seed

Each query reads the real preceding Store and retains its complete
measurement outcome. The same original seed's actual native dagger
follows them. Its Unit path, both measured paths, the full hidden state,
prior History and arbitrary external Reference remain in every block.
No classical program or oracle history is assigned a free inverse.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution
open scoped BigOperators
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
  {services : ClassicalOracleModel}

/-- This is the actual oracle-free native dagger of the same original seed word. -/
def unseedProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  (Seed.program physical).dagger (AlgorithmGate.oracleFreeAdjoints .empty)

/-- The real last query is followed by the actual native reverse seed. -/
def lastQueryCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.code params physical.within (services := services) 5).seq (physical.native
    (services := services) (unseedProgram physical))

/-- Both the last measured outcome and original reverse-seed Unit path survive. -/
def lastQueryRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 5 × Unit) :
    Store ctx × (services.HiddenState ×
      (History × (lastQueryCode (services := services) physical input).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (FirstOutcome := input.Outcome (services := services) 5) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 5) (physical.native
      (services := services) (unseedProgram physical)) (Instrument.retainedRecord
      (services := services) (input.record params physical.within (services := services)
      5)) (nativeRetainedRecord (services := services) physical (unseedProgram physical))
      original outcome

/-- The actual reverse seed acts after the actual measured-query return. -/
def lastQueryOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 5 × Unit) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (FirstOutcome := input.Outcome (services := services) 5) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 5)
      (Instrument.retainedRecord (services := services) (input.record params
      physical.within (services := services) 5)) (fun {_ : Type} reference original path
      => input.operator params physical.within (services := services) 5 environment
      reference original.1 path) (nativeRetainedOperator (services := services) physical
      (unseedProgram physical) environment) Reference original outcome

/-- The last paid query and actual reverse seed have their complete original matrix blocks. -/
lemma last_query_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (lastQueryCode (services := services) physical input).Path))) :
    (((lastQueryCode (services := services) physical input).execute environment Reference
      state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : input.Outcome (services := services) 5 × Unit,
          if lastQueryRecord (services := services) physical input original outcome = result then
            lastQueryOperator (services := services) physical input environment Reference
                original outcome * (state.block original).matrix *
              (lastQueryOperator (services := services) physical input environment Reference
                original outcome).conjTranspose
          else 0 := by
  dsimp only [lastQueryCode, lastQueryRecord, lastQueryOperator,
    Call.Control.model, ExecutionModel.kind]
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := input.Outcome (services := services) 5) (SecondOutcome := Unit)
    (input.code params physical.within (services := services) 5) (physical.native
      (services := services) (unseedProgram physical)) (Instrument.retainedRecord
      (services := services) (input.record params physical.within (services := services)
      5)) (nativeRetainedRecord (services := services) physical (unseedProgram physical))
      (fun {_ : Type} reference original path => input.operator params physical.within
      (services := services) 5 environment reference original.1 path)
      (nativeRetainedOperator (services := services) physical (unseedProgram physical)
      environment) environment
  have queryLaw := input.one_blocks params physical.within (services := services) 5 environment
  have nativeLaw := original_native_full_blocks (services := services) physical
    (unseedProgram physical) environment
  let firstBound := combine (by
    intro reference history finite source returned
    refine (queryLaw reference source returned).trans ?_
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    exact ite_decisions_irrel _ _ _ _)
  have complete := firstBound nativeLaw
  have applied := @complete Reference History historyFinite state result
  dsimp only [Call.Control.model, ExecutionModel.kind] at applied
  exact applied

/-- Both final paid queries use the original right-associated program and reverse seed. -/
def finalQueriesCode : Circuit (Call.Control.model services) ctx ctx false :=
  (input.code params physical.within (services := services) 4).seq (lastQueryCode
    (services := services) physical input)

/-- The two measured outcomes and actual reverse-seed Unit path remain chronological. -/
def finalQueriesRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 4 ×
      (input.Outcome (services := services) 5 × Unit)) :
    Store ctx × (services.HiddenState ×
      (History × (finalQueriesCode (services := services) physical input).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (FirstOutcome := input.Outcome (services := services) 4)
    (SecondOutcome := input.Outcome (services := services) 5 × Unit)
    (input.code params physical.within (services := services) 4) (lastQueryCode (services
      := services) physical input) (Instrument.retainedRecord (services := services)
      (input.record params physical.within (services := services) 4)) (lastQueryRecord
      (services := services) physical input) original outcome

/-- Each later physical operator reads its actual earlier returned Store. -/
def finalQueriesOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (outcome : input.Outcome (services := services) 4 ×
      (input.Outcome (services := services) 5 × Unit)) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (FirstOutcome := input.Outcome (services := services) 4)
    (SecondOutcome := input.Outcome (services := services) 5 × Unit)
    (input.code params physical.within (services := services) 4)
      (Instrument.retainedRecord (services := services) (input.record params
      physical.within (services := services) 4)) (fun {_ : Type} reference original path
      => input.operator params physical.within (services := services) 4 environment
      reference original.1 path) (lastQueryOperator (services := services) physical input
      environment) Reference original outcome

/-- The full original query4/query5/reverse-seed program keeps every joint matrix block. -/
lemma final_queries_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (finalQueriesCode (services := services) physical input).Path))) :
    (((finalQueriesCode (services := services) physical input).execute environment Reference
      state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : input.Outcome (services := services) 4 ×
          (input.Outcome (services := services) 5 × Unit),
          if finalQueriesRecord (services := services) physical input original outcome = result then
            finalQueriesOperator (services := services) physical input environment Reference
                original outcome * (state.block original).matrix *
              (finalQueriesOperator (services := services) physical input environment Reference
                original outcome).conjTranspose
          else 0 := by
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := input.Outcome (services := services) 4)
    (SecondOutcome := input.Outcome (services := services) 5 × Unit)
    (input.code params physical.within (services := services) 4) (lastQueryCode (services
      := services) physical input) (Instrument.retainedRecord (services := services)
      (input.record params physical.within (services := services) 4)) (lastQueryRecord
      (services := services) physical input) (fun {_ : Type} reference original path =>
      input.operator params physical.within (services := services) 4 environment reference
      original.1 path) (lastQueryOperator (services := services) physical input
      environment) environment
  have queryLaw := input.one_blocks params physical.within (services := services) 4 environment
  have lastLaw := last_query_code_blocks (services := services) physical input environment
  let firstBound := combine (by
    intro reference history finite source returned
    refine (queryLaw reference source returned).trans ?_
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    exact ite_decisions_irrel _ _ _ _)
  have complete := firstBound lastLaw
  exact @complete Reference History historyFinite state result

end
end Query.Sparse.Inputs

namespace Query.Sparse.Source.WindowProgramData
noncomputable section

/-- The actual finish component is exactly the original point-program child AST. -/
lemma finalQueriesCode_actual {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} :
    data.finalQueriesCode (services := services) =
      Inputs.finalQueriesCode (services := services) data.physical data.source := rfl

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
