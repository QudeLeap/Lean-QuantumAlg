/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Multiplication

/-! # Actual multiplication-return decision fibers

Every full first-prefix and second-reset outcome retains the original input
record and conditional matrix. The matrix register is explicit on both sides.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Inputs
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition
/-- Read the exact matrix of a retained execution-state block. -/
private def retainedStateBlockMatrix {Record : Type} [Fintype Record] {R : Register}
    (state : ExecutionState Record R) (record : Record) : HilbertOperator R :=
  (state.block record).matrix

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}

section
variable (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : State ctx Reference (services.HiddenState × History))
  (result : Store ctx × (services.HiddenState ×
        (History × (((source.clearedDivisionCode physical (services := services)).seq
          (source.code params physical.within (services := services) 2)).seq
            (enabledSquareCallCode (services := services) physical)).Path)))

/-- Expand the exact retained fiber using the decision instances of the matrix sum. -/
private lemma point_multiplication_fiber_expansion :
    @Eq (HilbertOperator (ctx.register.prod Reference))
      (pointMultiplicationBlocks (services := services) physical source
        environment Reference state result)
      (∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : (((source.Outcome (services := services) 0 ×
          source.Outcome (services := services) 1) ×
            Call.ResetOutcome (services := services) physical.frame) ×
          source.Outcome (services := services) 2) ×
          (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
            physical.frame) × Unit))),
          if pointMultiplicationRecord (services := services) physical source original
              outcome = result then
            pointMultiplicationOperator (services := services) physical source environment
                Reference original outcome * (state.block original).matrix *
              (pointMultiplicationOperator (services := services) physical source environment
                Reference original outcome).conjTranspose
          else 0) := by
  unfold pointMultiplicationBlocks
  let matrices := retainedStateBlockMatrix state
  exact pointRetainedKrausFiber_apply_decision (R := ctx.register.prod Reference)
    (pointMultiplicationRecord (services := services) physical source)
    (pointMultiplicationOperator (services := services) physical source environment Reference)
    result matrices
    (fun _ _ => inferInstance)

private lemma point_multiplication_matrix_sum :
    @Eq (HilbertOperator (ctx.register.prod Reference))
      ((((((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical)).execute
          environment Reference state).block result).matrix)
      (∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : (((source.Outcome (services := services) 0 ×
          source.Outcome (services := services) 1) ×
            Call.ResetOutcome (services := services) physical.frame) ×
          source.Outcome (services := services) 2) ×
          (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
            physical.frame) × Unit))),
          if pointMultiplicationRecord (services := services) physical source original
              outcome = result then
            pointMultiplicationOperator (services := services) physical source environment
                Reference original outcome * (state.block original).matrix *
              (pointMultiplicationOperator (services := services) physical source environment
                Reference original outcome).conjTranspose
          else 0) := by
  have actual := @point_multiplication_code_blocks params capacity ctx physical source services
    environment Reference History historyFinite state result
  have expanded := @point_multiplication_fiber_expansion params capacity ctx physical source
    services environment Reference History historyFinite state result
  exact Eq.trans actual expanded

end

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
