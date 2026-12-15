module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Ports

/-! # The actual bank H ports through both real lexical frames

The results remain the original writable references transported through
the actual table and feedback allocations. Physical stream positions are
the same original digit wires; no new physical or mathematical source is
allocated by this static geometry.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical.Window

namespace Query.Sparse.Source

private lemma placed_native_word_position_value {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1)) :
    (placedWordWires (QubitLayout.canonical (encoding capacity).width) same
      (Enable.layout capacity stream width bounded).source
      (Enable.layout capacity stream width bounded).source_injective index).val =
      (digitBit capacity stream width bounded index).wire.val := rfl

/-- The same actual two-frame result ports select the original native H word. -/
private lemma actual_bank_seed_ports_same_word
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth totalBits : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports outer totalBits
      (highRemaining + lowWidth + 1))
    (wirePosition : ∀ index, ports.wires index = commonWindowWire data index) :
    let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
    let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
    let current := actualWindowPortsTransport
      (actualWindowPortsTransport ports table.2.transport table.2.layoutWires)
      feedback.2.transport feedback.2.layoutWires
    let column := Sequence.bankColumnData data table.2 feedback.2
    current.wires = placedWordWires (QubitLayout.canonical (encoding capacity).width)
      column.physical.sameWires
      (Enable.layout capacity data.stream (highRemaining + lowWidth) data.bounded).source
      (Enable.layout capacity data.stream (highRemaining + lowWidth)
        data.bounded).source_injective := by
  intro table feedback current column
  apply Function.Embedding.ext
  intro index
  change positionsOfEqualWires table.1.quantumLayout feedback.1.quantumLayout
      feedback.2.layoutWires
      (positionsOfEqualWires outer.quantumLayout table.1.quantumLayout table.2.layoutWires
        (ports.wires index)) = _
  rw [wirePosition index]
  apply Fin.ext
  simp only [commonWindowWire, ordered_wire_position_value, placed_native_word_position_value]

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
