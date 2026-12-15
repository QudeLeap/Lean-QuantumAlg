/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Blank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Geometry

/-! # Canonical affine labels enter the real reset and selected physical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence EncodedBit
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def rawPointBasis {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) (raw : Raw capacity) : ctx.register.Index :=
  let layout := QubitLayout.canonical (encoding capacity).width
  basisOfEqualWires layout.toQuantum ctx.quantumLayout same
    (layout.basisEquiv.symm ((encoding capacity).encode raw))

private instance pointBasisDimensionNeZero (dimension : ℕ+) : NeZero (dimension : Nat) :=
  ⟨Nat.ne_of_gt dimension.property⟩

private lemma canonical_point_digit_zero {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) {width : Nat} (bound : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (bit : Fin (width + 1)) :
    let layout := QubitLayout.canonical (encoding capacity).width
    let target := digitBit capacity stream width bound bit
    let position := positionsOfEqualWires layout.toQuantum ctx.quantumLayout same target.wire
    rawPointBasis same (clearedPointLabel input numerator) position = 0 := by
  intro layout target position
  apply Fin.ext
  let raw := clearedPointLabel input numerator
  let basis := layout.basisEquiv.symm ((encoding capacity).encode raw)
  have retained := basisOfEqualWires_value layout.toQuantum ctx.quantumLayout same
    basis target.wire
  have encoded := congrArg Fin.val (target.targetBasisEquiv_first raw)
  have clear := cleared_point_digit_zero capacity stream width bound input numerator bit
  exact retained.trans (encoded.trans (congrArg (fun flag => (finTwoEquiv.symm flag).val) clear))

private lemma actual_window_scope_digit {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (bit : Fin (seedActiveWidth high low)) :
    let copied := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
    let physical := (bankTerminalColumnData bank).physical
    copied.wires bit = physical.windowPlacement.position
      (digitBit capacity bank.stream (high + low) bank.bounded bit).wire := by
  intro copied physical
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  change positionsOfEqualWires table.1.quantumLayout feedback.1.quantumLayout
    feedback.2.layoutWires
    (positionsOfEqualWires outer.quantumLayout table.1.quantumLayout table.2.layoutWires
      (ports.wires bit)) = _
  rw [positions bit]
  exact actual_bank_column_digit_position bank table.2 feedback.2 bit

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
