/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # The two real chronological point labels meet the actual selected reset support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma actual_bank_cleared_point_wire
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (ports : Ports ctx total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (input numerator : Fin (2 ^ capacity)) (bit : Fin (seedActiveWidth high low)) :
    rawPointBasis (ctx := ctx) bank.same (clearedPointLabel input numerator) (ports.wires bit) =
      0 := by
  rw [positions bit]
  exact canonical_point_digit_zero (ctx := ctx) bank.same bank.stream bank.bounded
    input numerator bit

private lemma paired_chronological_window_clear
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (ports : Ports ctx total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (Reference : Register) (processed : Nat)
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    {Record : Type} [Fintype Record]
    (state : State ctx (PairedExecutionReference scalarWidth Reference) Record)
    (supported : ∀ entry, PairRowSupport (state.block entry).matrix
      (pointBranchLabel bank.same witness offset Reference processed left first)
      (pointBranchLabel bank.same witness offset Reference processed right last)) :
    ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state := by
  intro bit
  let firstPoint := sparsePrefixAffine witness offset left processed
  let lastPoint := sparsePrefixAffine witness offset right processed
  let leftClear := actual_bank_cleared_point_wire bank ports positions
    (coordinateWord witness.curve firstPoint.x) (coordinateWord witness.curve firstPoint.y) bit
  let rightClear := actual_bank_cleared_point_wire bank ports positions
    (coordinateWord witness.curve lastPoint.x) (coordinateWord witness.curve lastPoint.y) bit
  let leftLabel := pointBranchLabel bank.same witness offset Reference processed left first
  let rightLabel := pointBranchLabel bank.same witness offset Reference processed right last
  exact pair_states_have_wire_support state leftLabel rightLabel (ports.wires bit) 0
    leftClear rightClear supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
