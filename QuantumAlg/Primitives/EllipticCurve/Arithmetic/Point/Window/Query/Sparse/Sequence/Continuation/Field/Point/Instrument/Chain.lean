/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Third

/-! # Actual first-prefix chain matrix fibers

The three actual query and full first-reset paths retain the entire input
record and its original conditional matrix. The decision sum is the same
finite Kraus fiber, independently of the proposition decision instance.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Inputs
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private lemma point_third_matrix_sum
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).Path))) :
    ((((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).execute
        environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : ((source.Outcome (services := services) 0 ×
          source.Outcome (services := services) 1) ×
            Call.ResetOutcome (services := services) physical.frame) ×
          source.Outcome (services := services) 2,
          if pointThirdRecord (services := services) physical source original outcome = result then
            pointThirdOperator (services := services) physical source environment Reference
                original outcome * (state.block original).matrix *
              (pointThirdOperator (services := services) physical source environment Reference
                original outcome).conjTranspose
          else 0 := by
  refine (point_third_code_blocks (services := services) physical source
    environment Reference state result).trans ?_
  unfold pointThirdBlocks
  exact pointRetainedKrausFiber_apply_decision (R := ctx.register.prod Reference)
    (pointThirdRecord (services := services) physical source)
    (pointThirdOperator (services := services) physical source environment Reference)
    result (fun original => (state.block original).matrix)
    (fun _ _ => inferInstance)

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
