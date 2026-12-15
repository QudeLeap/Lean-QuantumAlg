/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Multiplication.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail
import all QuantumAlg.Util.Logic.Ite

/-!
# Complete blocks of the literal Sparse point constructor

The accepted actual prefix and the original final children are composed
at their real returned Store, Hidden state and complete History. The
independent matrix family is computed from those same accepted records.
This constructor begins at the already seeded numerical entry: its Code
does not contain the separate original Seed or digit-H instructions.
No numerical field-result or resource equality is inferred from this CQ law.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData
noncomputable section
open Execution
open scoped BigOperators
local instance {Value : Type} : DecidableEq Value := Classical.decEq Value
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- These are the original exceptional-query/native group and final-query/reverse-seed children. -/
def pointTailCode : Circuit (Call.Control.model services) ctx ctx false :=
  Inputs.pointTailCode (services := services) data.physical data.source

/-- Every original measured and native path is retained in chronological order. -/
def pointTailRecord {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (data.source.Outcome (services := services) 3 × Unit) ×
      (data.source.Outcome (services := services) 4 ×
        (data.source.Outcome (services := services) 5 × Unit))) :
    Store ctx × (services.HiddenState ×
      (History × (data.pointTailCode (services := services)).Path)) :=
  Inputs.pointTailRecord (services := services) data.physical data.source original outcome

/-- The final matrices read the true complete preceding query/native return. -/
def pointTailOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (data.source.Outcome (services := services) 3 × Unit) ×
      (data.source.Outcome (services := services) 4 ×
        (data.source.Outcome (services := services) 5 × Unit))) :
    HilbertOperator (ctx.register.prod Reference) :=
  Inputs.pointTailOperator (services := services) data.physical data.source environment
    Reference original outcome

/-- Both accepted actual child laws supply every block of the original point tail. -/
lemma point_tail_code_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (data.pointTailCode (services := services)).Path))) :
    (((data.pointTailCode (services := services)).execute environment Reference state).block
      result).matrix =
      ∑ original : Call.Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : (data.source.Outcome (services := services) 3 × Unit) ×
          (data.source.Outcome (services := services) 4 ×
            (data.source.Outcome (services := services) 5 × Unit)),
          if data.pointTailRecord (services := services) original outcome = result then
            data.pointTailOperator environment Reference original outcome *
              (state.block original).matrix *
              (data.pointTailOperator environment Reference original outcome).conjTranspose
          else 0 := by
  have actual := @Inputs.point_tail_code_blocks params capacity ctx data.physical data.source
    services environment Reference History historyFinite state result
  exact actual

/-- This equality concerns the original literal AST and inserts no Seed or digit-H child. -/
lemma completePointCode_literal :
    data.completePointCode (services := services) =
      (data.divisionThenMultiplicationCode (services := services)).seq
        (data.pointTailCode (services := services)) := rfl

/-- The point tail acts on each actual complete first-prefix return block. -/
def pointTailOnReturnedBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : Store ctx × (services.HiddenState ×
      ((History × (data.divisionThenMultiplicationCode (services := services)).Path) ×
        (data.pointTailCode (services := services)).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  let weights := data.divisionThenMultiplicationBlocks environment Reference state
  ∑ original : Store ctx × (services.HiddenState ×
      (History × (data.divisionThenMultiplicationCode (services := services)).Path)),
    ∑ outcome : (data.source.Outcome (services := services) 3 × Unit) ×
      (data.source.Outcome (services := services) 4 ×
        (data.source.Outcome (services := services) 5 × Unit)),
      if data.pointTailRecord (services := services) original outcome = returned then
        let branch : HilbertOperator (ctx.register.prod Reference) :=
          data.pointTailOperator environment Reference original outcome
        thirdQueryConditionalSandwich branch (weights original)
      else 0

/-- The unchanged Core reassociation retains every path of the original complete Code. -/
def completePointBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.completePointCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  Instrument.sequenceBlocks (data.divisionThenMultiplicationCode (services := services))
    (data.pointTailCode (services := services)) Reference
    (data.pointTailOnReturnedBlocks environment Reference state)

/-- The real final children consume the actual full prefix, with no caller child certificate. -/
lemma pointTailOnReturnedState_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let first := data.divisionThenMultiplicationCode (services := services)
    let second := data.pointTailCode (services := services)
    let middle := first.execute environment Reference state
    (fun returned => ((second.execute environment Reference middle).block returned).matrix) =
      data.pointTailOnReturnedBlocks environment Reference state := by
  intro first second middle
  have firstActual := data.divisionThenMultiplicationCode_blocks environment Reference state
  funext returned
  have tailActual := data.point_tail_code_blocks environment Reference middle returned
  dsimp only [Call.Control.model, ExecutionModel.kind] at tailActual ⊢
  refine tailActual.trans ?_
  unfold pointTailOnReturnedBlocks
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  split_ifs with same
  · exact congrArg
      (thirdQueryConditionalSandwich (data.pointTailOperator environment
        Reference original outcome))
      (congrFun firstActual original)
  · rfl

/-- Complete actual Sparse point blocks retain every original Store, Hidden, History and Ref. -/
lemma complete_point_code_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned => (((data.completePointCode (services := services)).execute
      environment Reference state).block returned).matrix) =
      data.completePointBlocks environment Reference state := by
  dsimp only [completePointCode, completePointBlocks, divisionThenMultiplicationCode,
    pointTailCode, Call.Control.model, ExecutionModel.kind]
  have secondActual := data.pointTailOnReturnedState_blocks environment Reference state
  let combine := @Instrument.sequenceBlocks_actual (Call.Control.model services) ctx false
    (data.divisionThenMultiplicationCode (services := services))
    (data.pointTailCode (services := services)) environment Reference History historyFinite state
    ((data.divisionThenMultiplicationCode (services := services)).execute
      environment Reference state)
  let withFirst := combine rfl
  let withBlocks := withFirst (data.pointTailOnReturnedBlocks environment Reference state)
  have applied := withBlocks secondActual
  dsimp only [Call.Control.model, ExecutionModel.kind] at applied
  exact applied

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
