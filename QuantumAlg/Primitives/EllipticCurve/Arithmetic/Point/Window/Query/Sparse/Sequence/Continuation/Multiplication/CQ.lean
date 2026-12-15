/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Multiplication.Code

/-!
# Actual first-division, third-query and measured-multiplication blocks

The selected square and complete second Call read each real returned
third-query Store. The independent matrix prediction keeps the original
first-division family, all measured and native paths, persistent services,
prior History and the external Reference. Every child law is supplied
internally by its actual accepted program.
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

/-- This genuine prefix uses the exact first two children of the complete point program. -/
def divisionThenMultiplicationCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.divisionThenThirdCode (services := services)).seq
    (Inputs.enabledSquareCallCode (services := services) data.physical)

/-- The original point-program child and this accepted actual suffix have the same literal AST. -/
lemma divisionThenMultiplicationCode_original :
    data.divisionThenMultiplicationCode (services := services) =
      (data.divisionThenThirdCode (services := services)).seq
        (data.multiplicationSuffixCode (services := services)) := rfl

/-- The full suffix acts on each actual third-query return without discarding any record. -/
def multiplicationOnReturnedBlocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : Store ctx × (services.HiddenState ×
      ((History × (data.divisionThenThirdCode (services := services)).Path) ×
        (Inputs.enabledSquareCallCode (services := services) data.physical).Path))) :
    HilbertOperator (ctx.register.prod Reference) :=
  let weights := data.divisionThenThirdBlocks environment Reference state
  ∑ original : Store ctx × (services.HiddenState ×
      (History × (data.divisionThenThirdCode (services := services)).Path)),
    ∑ outcome : Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
      data.physical.frame) × Unit)),
      if Inputs.enabledSquareCallRecord (services := services) data.physical
          original outcome = returned then
        let branch : HilbertOperator (ctx.register.prod Reference) :=
          Inputs.enabledSquareCallOperator (services := services)
            data.physical environment Reference original outcome
        thirdQueryConditionalSandwich branch (weights original)
      else 0

/-- The same complete sequence prediction has the original chronological path association. -/
def divisionThenMultiplicationBlocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.divisionThenMultiplicationCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  Instrument.sequenceBlocks (data.divisionThenThirdCode (services := services))
    (Inputs.enabledSquareCallCode (services := services) data.physical) Reference
    (data.multiplicationOnReturnedBlocks environment Reference state)

/-- Each actual suffix matrix consumes the true complete first-division and third-query state. -/
lemma multiplicationOnReturnedState_blocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let first := data.divisionThenThirdCode (services := services)
    let second := Inputs.enabledSquareCallCode (services := services) data.physical
    let middle := first.execute environment Reference state
    (fun returned => ((second.execute environment Reference middle).block returned).matrix) =
      data.multiplicationOnReturnedBlocks environment Reference state := by
  intro first second middle
  have firstActual := data.divisionThenThirdCode_blocks environment Reference state
  funext returned
  have suffixActual := Inputs.enabled_square_call_code_blocks (services := services)
    data.physical environment Reference middle returned
  dsimp only [Call.Control.model, ExecutionModel.kind] at suffixActual ⊢
  refine suffixActual.trans ?_
  unfold multiplicationOnReturnedBlocks
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  split_ifs with same
  · exact congrArg
      (thirdQueryConditionalSandwich
        (Inputs.enabledSquareCallOperator (services := services) data.physical environment
          Reference original outcome))
      (congrFun firstActual original)
  · rfl

/-- The real measured second Call is composed with the unchanged complete first prefix. -/
lemma divisionThenMultiplicationCode_blocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned => (((data.divisionThenMultiplicationCode (services := services)).execute
      environment Reference state).block returned).matrix) =
      data.divisionThenMultiplicationBlocks environment Reference state := by
  dsimp only [divisionThenMultiplicationCode, divisionThenMultiplicationBlocks,
    Call.Control.model, ExecutionModel.kind]
  have secondActual := data.multiplicationOnReturnedState_blocks environment Reference state
  let combine := @Instrument.sequenceBlocks_actual (Call.Control.model services) ctx false
    (data.divisionThenThirdCode (services := services))
    (Inputs.enabledSquareCallCode (services := services) data.physical)
    environment Reference History historyFinite state
    ((data.divisionThenThirdCode (services := services)).execute environment Reference state)
  let withFirst := combine rfl
  let withBlocks := withFirst
    (data.multiplicationOnReturnedBlocks environment Reference state)
  have applied := withBlocks secondActual
  dsimp only [Call.Control.model, ExecutionModel.kind] at applied
  exact applied

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
