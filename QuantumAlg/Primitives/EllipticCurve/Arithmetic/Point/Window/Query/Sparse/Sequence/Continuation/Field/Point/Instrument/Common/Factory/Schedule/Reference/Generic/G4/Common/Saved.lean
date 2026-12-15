/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Saved.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Actual.Bank
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Segments.Factor

/-! # Saved preparation through the two-scope window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

/-- The native H run with a saved source action agrees with the full paid window followed
by that action, including both lexical releases and the complete execution history. -/
lemma common_boundary_run_native_saved
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth active : Nat}
    {outer : RuntimeCtx .quantum} {S Rest : Register}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    (tail : UnitaryOperator Rest) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History)) :
    let saved := savedPreparation (ctx := outer) partition Reference
      (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference))
    data.common_boundary_run services environment (S.prod Reference)
      (fun tableAllocation feedbackAllocation =>
        data.commonFeedbackNativeOperator tableAllocation feedbackAllocation
          (services := services) environment (S.prod Reference))
      (state.applyUnitary (fun _ => saved)) =
      ((data.commonCode services).execute environment (S.prod Reference) state).applyUnitary
        (fun _ => saved) := by
  intro saved
  have native := data.common_boundary_run_native services environment (S.prod Reference)
    (state.applyUnitary (fun _ => saved))
  have natural := data.commonCode_reference_natural services environment
  exact native.trans (natural.savedPreparation_commutes partition tail Reference state)

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
