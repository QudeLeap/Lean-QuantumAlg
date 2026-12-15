/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Hadamard.Preparation.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Ports.Word
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Support.Wires
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Sequence.State

/-! # Actual reset and paid bank support for digit preparation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

namespace Query.Sparse.Source

private lemma physical_zero_supported_of_wires
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History)
    (every : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :
    WindowProgramData.PhysicalZeroSupported ports Reference state :=
  fun record basis absent =>
    window_source_bank_zero_support ports.wires ports.qubits state every record basis absent

private lemma transported_bank_port_at_column_digit
    {outer middle inner : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports outer totalBits active)
    (first : Transport outer middle) (second : Transport middle inner)
    (firstWires : outer.quantumLayout.wires = middle.quantumLayout.wires)
    (secondWires : middle.quantumLayout.wires = inner.quantumLayout.wires)
    (bit : Fin active) {original : Fin outer.systemCount} (same : ports.wires bit = original)
    {target : Fin inner.systemCount}
    (placed : positionsOfEqualWires middle.quantumLayout inner.quantumLayout secondWires
      (positionsOfEqualWires outer.quantumLayout middle.quantumLayout firstWires original) =
      target) :
    (actualWindowPortsTransport (actualWindowPortsTransport ports first firstWires)
      second secondWires).wires bit = target := by
  change positionsOfEqualWires middle.quantumLayout inner.quantumLayout secondWires
    (positionsOfEqualWires outer.quantumLayout middle.quantumLayout firstWires
      (ports.wires bit)) = target
  rw [same]
  exact placed

section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth totalBits : Nat} {outer : RuntimeCtx .quantum}
  (data :
    Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (ports : Ports outer totalBits (highRemaining + lowWidth + 1))
  (scratch : CWriteRef outer (.finite 2))
  (wirePosition : ∀ bit, ports.wires bit = commonWindowWire data bit)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

include wirePosition in
/-- The actual reset and paid scopes put the Seed output on physical zero support. -/
private lemma actual_reset_bank_physical_zero_supported :
    let resetState := (actualWindowResetCode ports scratch services).execute environment
      Reference state
    let source := actualBankSeedHSource data services environment Reference resetState
    let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
    let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
    let column := Sequence.bankColumnData data table.2 feedback.2
    let actualPorts := actualWindowPortsTransport
      (actualWindowPortsTransport ports table.2.transport table.2.layoutWires)
      feedback.2.transport feedback.2.layoutWires
    let seeded := Seed.windowSeedState column.physical environment Reference source.state
    WindowProgramData.PhysicalZeroSupported actualPorts Reference seeded := by
  intro resetState source table feedback column actualPorts seeded
  apply physical_zero_supported_of_wires actualPorts Reference seeded
  intro bit
  have columnPosition := actual_bank_column_digit_position data table.2 feedback.2 bit
  have position := transported_bank_port_at_column_digit ports table.2.transport
    feedback.2.transport table.2.layoutWires feedback.2.layoutWires bit (wirePosition bit)
    columnPosition
  have physical := actual_reset_bank_h_input_supported data ports scratch wirePosition services
    environment Reference state bit
  exact zero_wire_supported_of_eq seeded position.symm physical

include wirePosition in
/-- The reset and two real scopes supply the physical zero required to replace the native H. -/
lemma actual_reset_bank_native_preparation :
    let resetState := (actualWindowResetCode ports scratch services).execute environment
      Reference state
    let source := actualBankSeedHSource data services environment Reference resetState
    let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
    let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
    let column := Sequence.bankColumnData data table.2 feedback.2
    let actualPorts := actualWindowPortsTransport
      (actualWindowPortsTransport ports table.2.transport table.2.layoutWires)
      feedback.2.transport feedback.2.layoutWires
    let seeded := Seed.windowSeedState column.physical environment Reference source.state
    seeded.applyUnitary (fun _ => column.commonChainNativeDigitOperator
      (services := services) environment Reference) =
      seeded.applyUnitary (fun _ =>
        WindowProgramData.placedPreparationUnitary actualPorts environment.quantum Reference) := by
  intro resetState source table feedback column actualPorts seeded
  have same := actual_bank_seed_ports_same_word data ports wirePosition
  have support := actual_reset_bank_physical_zero_supported data ports scratch
    wirePosition services environment Reference state
  exact column.common_chain_seed_native_preparation actualPorts same
    environment Reference source.state support

end

end Query.Sparse.Source

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
