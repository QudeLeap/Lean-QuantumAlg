/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Saved

/-! # The actual bank and the saved reference operation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum} {S Rest : Register}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  (partition : S.Index ≃ (Qubits (highRemaining + lowWidth + 1)).Index × Rest.Index)
  (tail : UnitaryOperator Rest) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))

private def savedNativeBankRun :=
  let saved := savedPreparation (ctx := outer) partition Reference
    (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference))
  data.common_boundary_run services environment (S.prod Reference)
    (fun tableAllocation feedbackAllocation => data.commonFeedbackNativeOperator
      tableAllocation feedbackAllocation (services := services) environment (S.prod Reference))
    (state.applyUnitary (fun _ => saved))

private def savedCommonWindowRun :=
  let saved := savedPreparation (ctx := outer) partition Reference
    (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference))
  ((data.commonCode services).execute environment (S.prod Reference) state).applyUnitary
    (fun _ => saved)


end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
