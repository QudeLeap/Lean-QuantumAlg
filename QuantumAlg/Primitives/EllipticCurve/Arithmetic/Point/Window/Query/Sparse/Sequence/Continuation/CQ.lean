/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Completion.Native
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks

/-!
# Complete third-query blocks after the actual cleared division

The prediction uses the original complete division Kraus family and the
third query's own retained record and operator. The latter reads each real
returned division Store. All hidden state, external Reference, prior History,
both first-query outcomes, the reset path and the third outcome remain.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution
open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

private def thirdQueryConditionalSandwich {Space : Register}
    (branch weight : HilbertOperator Space) : HilbertOperator Space :=
  branch * weight * branch.conjTranspose

/-- The third-query prediction consumes the original native first-division matrix fibers. -/
def thirdQueryBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : Store ctx × (services.HiddenState ×
      ((History × (data.source.clearedDivisionCode data.physical (services := services)).Path) ×
        (data.source.code params data.physical.within (services := services) 2).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  let weights := GenericConditionalCQ.fullNativeBlocks data environment state
  ∑ middle : Store ctx × (services.HiddenState ×
      (History × (data.source.clearedDivisionCode data.physical (services := services)).Path)),
    ∑ outcome : data.source.Outcome (services := services) 2,
      if Instrument.retainedRecord (data.source.record params data.physical.within 2)
          middle outcome = returned then
        let branch : HilbertOperator (ctx.register.prod Reference) :=
          data.source.operator params data.physical.within 2
            environment Reference middle.1 outcome
        thirdQueryConditionalSandwich branch (weights middle)
      else 0

/-- The independent continuation family retains the actual sequence's complete path association. -/
def divisionThenThirdBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.divisionThenThirdCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  Instrument.sequenceBlocks (data.source.clearedDivisionCode data.physical)
    (data.source.code params data.physical.within 2) Reference
    (data.thirdQueryBlocks environment Reference state)

/-- Every third-query matrix reads the actual complete first-division output state. -/
lemma thirdQueryOnReturnedState_blocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let first := data.source.clearedDivisionCode data.physical (services := services)
    let third := data.source.code params data.physical.within (services := services) 2
    let middle := first.execute environment Reference state
    (fun returned => ((third.execute environment Reference middle).block returned).matrix) =
      data.thirdQueryBlocks environment Reference state := by
  intro first third middle
  have firstActual := GenericConditionalCQ.full_native_blocks_actual data environment state
  funext returned
  refine (data.source.one_blocks params data.physical.within 2 environment Reference
    middle returned).trans ?_
  unfold thirdQueryBlocks
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  split_ifs with same
  · rw [show (middle.block original).matrix =
      GenericConditionalCQ.fullNativeBlocks data environment state original from
        congrFun firstActual original]
    rfl
  · rfl

/-- The real third query consumes each actual first-division output, on arbitrary joint inputs. -/
lemma divisionThenThirdCode_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned => (((data.divisionThenThirdCode (services := services)).execute
      environment Reference state).block returned).matrix) =
        data.divisionThenThirdBlocks environment Reference state := by
  let first := data.source.clearedDivisionCode data.physical (services := services)
  let third := data.source.code params data.physical.within (services := services) 2
  let middle := first.execute environment Reference state
  have thirdActual := data.thirdQueryOnReturnedState_blocks environment Reference state
  exact Instrument.sequenceBlocks_actual first third environment Reference state middle rfl
    (data.thirdQueryBlocks environment Reference state) thirdActual

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
