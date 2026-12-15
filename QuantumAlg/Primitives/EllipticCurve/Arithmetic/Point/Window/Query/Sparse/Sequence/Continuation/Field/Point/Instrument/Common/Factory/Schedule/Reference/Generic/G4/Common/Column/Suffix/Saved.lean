/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Suffix.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Suffix.Naturality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Saved.Preparation
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Segments.Factor

/-! # Actual after-H suffix with a saved source action -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

namespace Query.Sparse.Source.WindowProgramData

/-- The original after-H circuit commutes with the saved action on its untouched source tail. -/
lemma common_chain_after_h_saved_preparation_natural
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {S Rest : Register}
    (partition : S.Index ≃ (Qubits (highRemaining + lowWidth + 1)).Index × Rest.Index)
    (tail : UnitaryOperator Rest)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx (S.prod Reference) (services.HiddenState × History)) :
    let suffix := data.commonChainAfterHCode (services := services)
    let action := savedPreparation (ctx := ctx) partition Reference
      (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference))
    suffix.execute environment (S.prod Reference) (state.applyUnitary (fun _ => action)) =
      (suffix.execute environment (S.prod Reference) state).applyUnitary (fun _ => action) := by
  intro suffix action
  have natural := data.commonChainAfterHCode_reference_natural environment
  exact natural.savedPreparation_commutes partition tail Reference state

end Query.Sparse.Source.WindowProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
