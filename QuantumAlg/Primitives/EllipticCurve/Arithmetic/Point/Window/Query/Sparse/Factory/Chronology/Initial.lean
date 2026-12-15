/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Allocation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands

/-! # The one actual retained allocation carries every paid input read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma allocate_preserves_read_support {ctx : RuntimeCtx .quantum} {Reference : Register}
    {shape : CShape} (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (count : Nat) (input : CInputRef ctx shape)
    (valid : shape.Value → Prop)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ReadSupport state input valid) :
    ReadSupport
      ((MeasurementCells.allocate (model := Call.Control.model services) ctx 2 count).execute
        environment Reference state)
      (MeasurementCells.liftInput 2 input count) valid := by
  intro returned positive
  let code := MeasurementCells.allocate (model := Call.Control.model services) ctx 2 count
  let output := code.execute environment Reference state
  obtain ⟨⟨basis, reference⟩, live⟩ := density_has_live_diagonal (output.block returned) positive
  let placed := MeasurementCells.basisEquiv ctx 2 count
  let before := placed.symm basis
  have incoming : (output.block returned).matrix (placed before, reference)
      (placed before, reference) ≠ 0 := by
    simpa only [before, Equiv.apply_symm_apply] using live
  obtain ⟨original, store, nonzero⟩ :=
    live_allocated_source environment 2 state count returned before reference incoming
  have validOriginal := supported original
    ((state.block original).mass_pos_of_diagonal_ne_zero _ nonzero)
  have originalRead := MeasurementCells.read_pushStore_liftInput 2 count original.1 input
  have sameRead := (congrArg
    (fun value : Store (MeasurementCells.context ctx 2 count) =>
      value.read (MeasurementCells.liftInput 2 input count)) store.symm).trans originalRead
  exact (congrArg valid sameRead).mpr validOriginal

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
