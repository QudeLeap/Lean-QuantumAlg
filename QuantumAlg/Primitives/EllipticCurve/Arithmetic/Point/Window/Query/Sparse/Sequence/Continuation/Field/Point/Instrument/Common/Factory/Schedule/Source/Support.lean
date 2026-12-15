/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Seed.Support



/-! # Physical support at the genuine Source state after the actual paid classical prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Source

private lemma zero_wire_supported_of_eq {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) {left right : Fin ctx.systemCount}
    (same : left = right) (supported : QuditShift.WireSupported left 0 state) :
    QuditShift.WireSupported right 0 state := by
  cases same
  exact supported

private def bankSeedModulusSpec {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params) : ModulusSpec capacity :=
  { modulus := Arithmetic.Sparse.modulus params
    two_le := nontrivial
    le_capacity := (Nat.le_of_lt (Arithmetic.Sparse.modulus_lt_capacity params)).trans
      (Nat.pow_le_pow_right (by decide) within) }

section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (data : Sequence.BankScopeProgramData params capacity rowCount
    highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))
  (bit : Fin (highRemaining + lowWidth + 1))
  (supported : QuditShift.WireSupported (commonWindowWire data bit) 0 state)

include supported in
/-- Both lexical sources and the paid table retain a real supported digit at the Seed input. -/
private lemma actual_bank_seed_input_supported :
    let source := actualBankSeedHSource data services environment Reference state
    QuditShift.WireSupported
      (source.physical.windowPlacement.position
        (digitBit capacity source.stream source.width source.bounded bit).wire) 0 source.state := by
  intro source
  let tableShapes := Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))
  let feedbackShapes := Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)
  let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
  let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
  let paidTable := Sequence.bankTableData (highRemaining := highRemaining)
    (lowWidth := lowWidth) data.frame data.row table.2
  let spec := bankSeedModulusSpec data.within data.nontrivial
  let focus := commonWindowWire data bit
  have paidSupport := actual_paid_table_feedback_wire_supported (outer := outer)
    tableShapes feedbackShapes paidTable spec services environment Reference state focus supported
  have samePosition := actual_bank_column_digit_position data table.2 feedback.2 bit
  have transported := zero_wire_supported_of_eq source.state samePosition paidSupport
  exact transported

end

/-- The actual Seed execution transports the proven Source-input support to its H boundary. -/
private lemma actual_bank_h_input_supported
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (bit : Fin (highRemaining + lowWidth + 1))
    (supported : QuditShift.WireSupported (commonWindowWire data bit) 0 state) :
    let source := actualBankSeedHSource data services environment Reference state
    QuditShift.WireSupported
      (source.physical.windowPlacement.position
        (digitBit capacity source.stream source.width source.bounded bit).wire) 0
      ((Seed.code (services := services) source.physical).execute source.environment Reference
        source.state) := by
  intro source
  have zero := actual_bank_seed_input_supported data services environment Reference state bit
    supported
  exact actual_window_seed_supported source.physical services source.environment source.stream
    source.width source.bounded bit Reference source.state zero

/-- The literal reset establishes the actual bank H input without any caller support premise. -/
private lemma actual_reset_bank_h_input_supported
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth totalBits : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports outer totalBits
      (highRemaining + lowWidth + 1))
    (scratch : CWriteRef outer (.finite 2))
    (wirePosition : ∀ index, ports.wires index = commonWindowWire data index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (bit : Fin (highRemaining + lowWidth + 1)) :
    let source := actualBankSeedHSource data services environment Reference
      ((actualWindowResetCode ports scratch services).execute environment Reference state)
    QuditShift.WireSupported
      (source.physical.windowPlacement.position
        (digitBit capacity source.stream source.width source.bounded bit).wire) 0
      ((Seed.code (services := services) source.physical).execute source.environment Reference
        source.state) := by
  intro source
  have zero := actual_window_reset_supported ports scratch services environment Reference state bit
  have physicalZero := Eq.mp (congrArg (fun wire : Fin outer.systemCount =>
    QuditShift.WireSupported wire 0
      ((actualWindowResetCode ports scratch services).execute environment Reference state))
    (wirePosition bit)) zero
  exact (actual_bank_h_input_supported data services environment Reference
    ((actualWindowResetCode ports scratch services).execute environment Reference state)
    bit physicalZero)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
