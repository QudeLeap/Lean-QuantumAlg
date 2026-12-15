/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum

/-! # The complete state after the actual common window Seed -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution

noncomputable section

namespace Query.Sparse.Seed

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]

/-- The original Seed returns its complete block state with its actual unit path. -/
private def windowSeedState (state : State ctx Reference (services.HiddenState × History)) :
    State ctx Reference (services.HiddenState × (History × Unit)) :=
  (code (services := services) physical).execute environment Reference state

/-- This state is the exact Seed interpreter output on the original input. -/
private lemma execute_eq_windowSeedState
    (state : State ctx Reference (services.HiddenState × History)) :
    (code (services := services) physical).execute environment Reference state =
      windowSeedState physical environment Reference state := rfl

/-- Reference covariance holds on this same full post-Seed state. -/
private lemma windowSeedState_reference_natural
    (operator : UnitaryOperator Reference)
    (state : State ctx Reference (services.HiddenState × History)) :
    windowSeedState physical environment Reference
        (state.applyUnitary (fun _ =>
          UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator)) =
      (windowSeedState physical environment Reference state).applyUnitary (fun _ =>
        UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator) :=
  (unitary_reference_natural (allowAllocation := false) (native physical) environment)
    Reference operator state

end Query.Sparse.Seed

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
