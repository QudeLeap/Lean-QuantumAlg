/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Util.Logic.Ite

/-!
# The actual last three Sparse query occurrences and original native instructions

Physical parameters and actual Inputs are data variables. Both child
laws come internally from their real programs and complete records.
All Store, Hidden state, History, Reference and original paths remain.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution
open scoped BigOperators
local instance {Value : Type} : DecidableEq Value := Classical.decEq Value
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
  {services : ClassicalOracleModel}

/-- These are the original exceptional-query/native group and final-query/reverse-seed children. -/
def pointTailCode : Circuit (Call.Control.model services) ctx ctx false :=
  (fourthGroupCode (services := services) physical input).seq
    (finalQueriesCode (services := services) physical input)

/-- Every original measured and native path is retained in chronological order. -/
def pointTailRecord {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (input.Outcome (services := services) 3 × Unit) ×
      (input.Outcome (services := services) 4 ×
        (input.Outcome (services := services) 5 × Unit))) :
    Store ctx × (services.HiddenState ×
      (History × (pointTailCode physical input (services := services)).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (fourthGroupCode (services := services) physical input)
    (finalQueriesCode (services := services) physical input)
    (fourthGroupRecord (services := services) physical input)
    (finalQueriesRecord (services := services) physical input) original outcome

/-- The final matrices read the true complete preceding query/native return. -/
def pointTailOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (input.Outcome (services := services) 3 × Unit) ×
      (input.Outcome (services := services) 4 ×
        (input.Outcome (services := services) 5 × Unit))) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (fourthGroupCode (services := services) physical input)
    (fourthGroupRecord (services := services) physical input)
    (fourthGroupOperator (services := services) physical input environment)
    (finalQueriesOperator (services := services) physical input environment)
    Reference original outcome

/-- Both accepted actual child laws supply every block of the original point tail. -/
lemma point_tail_code_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (pointTailCode physical input (services := services)).Path))) :
    (((pointTailCode physical input (services := services)).execute
      environment Reference state).block result).matrix =
      ∑ original : Call.Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : (input.Outcome (services := services) 3 × Unit) ×
          (input.Outcome (services := services) 4 ×
            (input.Outcome (services := services) 5 × Unit)),
          if pointTailRecord physical input (services := services) original outcome = result then
            pointTailOperator physical input environment Reference original outcome *
              (state.block original).matrix *
              (pointTailOperator physical input environment Reference original
                outcome).conjTranspose
          else 0 := by
  dsimp only [pointTailCode, pointTailRecord, pointTailOperator,
    Call.Control.model, ExecutionModel.kind]
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := input.Outcome (services := services) 3 × Unit)
    (SecondOutcome := input.Outcome (services := services) 4 ×
      (input.Outcome (services := services) 5 × Unit))
    (fourthGroupCode (services := services) physical input)
    (finalQueriesCode (services := services) physical input)
    (fourthGroupRecord (services := services) physical input)
    (finalQueriesRecord (services := services) physical input)
    (fourthGroupOperator (services := services) physical input environment)
    (finalQueriesOperator (services := services) physical input environment)
    environment
  have firstLaw := fourth_group_code_blocks (services := services) physical
    input environment
  have secondLaw := final_queries_code_blocks (services := services) physical
    input environment
  let withFirst := combine firstLaw
  have complete := withFirst secondLaw
  exact @complete Reference History historyFinite state result


end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
