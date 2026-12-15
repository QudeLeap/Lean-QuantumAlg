module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Components.QuditShift.Reset.Circuit
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Measurement.Cells.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical

/-! # Retained Fourier results, bank transport and the physical reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
noncomputable section
namespace Query.Sparse.Source

private def windowResultIndex (totalBits : Nat)
    (position : QuantumFourierTransform.Semiclassical.Window.BitPosition totalBits) :
    Fin (2 * totalBits + 1) :=
  (finProdFinEquiv position).succ

private lemma windowResultIndex_injective (totalBits : Nat) :
    Function.Injective (windowResultIndex totalBits) := by
  intro left right same
  exact finProdFinEquiv.injective (Fin.succ_injective _ same)

/-- The actual retained prefix preserves each original storage key and role. -/
private def windowResultTransport (ctx : RuntimeCtx .quantum) :
    (count : Nat) → Transport ctx (MeasurementCells.context ctx 2 count)
  | 0 => Transport.id ctx
  | count + 1 =>
      let prior := MeasurementCells.context ctx 2 count
      let before := windowResultTransport ctx count
      { liftStorage := fun ref => (before.liftStorage ref).underRetained
          prior.canonicalFreshKey (.finite 2) prior.canonicalFreshKey_fresh
        liftStorage_key := fun ref => before.liftStorage_key ref
        liftStorage_role := fun ref => before.liftStorage_role ref }

private lemma windowResultSameWires (ctx : RuntimeCtx .quantum) (count : Nat) :
    ctx.quantumLayout.wires = (MeasurementCells.context ctx 2 count).quantumLayout.wires :=
  (quantumLayout_wires_of_quantumWires
    (MeasurementCells.context_quantumWires ctx 2 count)).symm

private def retainedWindowResults (ctx : RuntimeCtx .quantum) (totalBits : Nat)
    (position : QuantumFourierTransform.Semiclassical.Window.BitPosition totalBits) :=
  MeasurementCells.reference ctx 2 (2 * totalBits + 1) (windowResultIndex totalBits position)

private lemma retainedWindowResults_distinct (ctx : RuntimeCtx .quantum) (totalBits : Nat) :
    Function.Injective (fun position => (retainedWindowResults ctx totalBits position).key) := by
  intro left right same
  exact windowResultIndex_injective totalBits
    (MeasurementCells.reference_key_injective ctx 2 (2 * totalBits + 1) same)

/-- Cell zero is distinct from every real two-stream result reference. -/
private lemma retainedWindowReset_separate (ctx : RuntimeCtx .quantum) (totalBits : Nat)
    (position : QuantumFourierTransform.Semiclassical.Window.BitPosition totalBits) :
    (MeasurementCells.reference ctx 2 (2 * totalBits + 1) 0).key ≠
      (retainedWindowResults ctx totalBits position).key := by
  intro same
  have index := MeasurementCells.reference_key_injective ctx 2 (2 * totalBits + 1) same
  have values := congrArg Fin.val index
  simp only [windowResultIndex, Fin.val_zero, Fin.val_succ] at values
  omega

/-- Every new result avoids every old typed writable cell, including all ten table cells. -/
private lemma retainedWindowResults_avoid_old (ctx : RuntimeCtx .quantum) (totalBits : Nat)
    {shape : CShape} (output : CWriteRef ctx shape)
    (position : QuantumFourierTransform.Semiclassical.Window.BitPosition totalBits) :
    (retainedWindowResults ctx totalBits position).key ≠
      (MeasurementCells.liftWrite 2 output (2 * totalBits + 1)).key := by
  have free := MeasurementCells.reference_not_mem_liftInput 2
    (.storage output.toCStorageRef) (2 * totalBits + 1) (windowResultIndex totalBits position)
  simpa only [retainedWindowResults, MeasurementCells.liftInput_storage,
    CInputRef.storageKeys,
    List.mem_singleton] using free

/-- Retain the original bank under the existing prefix of measurement cells. -/
private def windowResultBank {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx) (count : Nat) :
    OwnedBank (MeasurementCells.context ctx 2 count) :=
  MeasurementCells.ownedBank bank 2 count

private lemma windowResultBank_layout {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)
    (count : Nat) : (windowResultBank bank count).layout.wires = bank.layout.wires := rfl

/-- Construct the same actual bank descriptor in an arbitrary real transported context. -/
private def actualWindowBankTransportData {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx inner : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (lift : Transport ctx inner)
    (same : ctx.quantumLayout.wires = inner.quantumLayout.wires)
    (actualBank : OwnedBank inner) (whole : actualBank.layout.wires = inner.quantumLayout.wires) :
    Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth inner where
  within := data.within
  odd := data.odd
  nontrivial := data.nontrivial
  same := data.same.trans same
  bank := actualBank
  wholeBank := whole
  frame := by
    exact (ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame.transport
      (inner := inner) data.frame lift)
  row := data.row
  stream := data.stream
  bounded := data.bounded
  fits := data.fits

private def retainWindowBankData {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (totalBits : Nat) :
    Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth
      (MeasurementCells.context ctx 2 (2 * totalBits + 1)) := by
  exact (actualWindowBankTransportData data
    (windowResultTransport ctx (2 * totalBits + 1))
    (windowResultSameWires ctx (2 * totalBits + 1))
    (windowResultBank data.bank (2 * totalBits + 1))
    ((windowResultBank_layout data.bank (2 * totalBits + 1)).trans
      (data.wholeBank.trans (windowResultSameWires ctx (2 * totalBits + 1)))))

private def commonWindowWire {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (bit : Fin (highRemaining + lowWidth + 1)) : Fin ctx.systemCount :=
  positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout data.same
      (digitBit capacity data.stream (highRemaining + lowWidth) data.bounded bit).wire

private lemma commonWindowWire_injective {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx) :
    Function.Injective (commonWindowWire data) := by
  intro left right same
  exact digitBit_injective capacity data.stream _ data.bounded
    ((positionsOfEqualWires _ _ data.same).injective same)

private lemma commonWindowWire_qubit {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (bit : Fin (highRemaining + lowWidth + 1)) :
    (ctx.quantumLayout.wire (commonWindowWire data bit)).dimension = 2 :=
  congrArg QuantumWire.dimension
    ((wireAtCorrespondingPosition _ _ data.same
      (digitBit capacity data.stream _ data.bounded bit).wire).trans
        (QubitLayout.toQuantum_wire _ _))

private def retainedWindowPorts {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (totalBits start : Nat) (within : start + (highRemaining + lowWidth + 1) ≤ totalBits) :
    QuantumFourierTransform.Semiclassical.Window.Ports
      (MeasurementCells.context ctx 2 (2 * totalBits + 1)) totalBits
      (highRemaining + lowWidth + 1) where
  stream := data.stream
  start := start
  within := within
  wires := ⟨commonWindowWire (retainWindowBankData data totalBits),
    commonWindowWire_injective (retainWindowBankData data totalBits)⟩
  qubits := commonWindowWire_qubit (retainWindowBankData data totalBits)
  results := retainedWindowResults ctx totalBits
  results_injective := retainedWindowResults_distinct ctx totalBits

/-- The actual same-cell MZ/negative-shift word in an arbitrary real physical context. -/
private def actualWindowResetCode {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    Circuit (Call.Control.model services) ctx ctx := by
  exact (.embed (ContextEmbedding.identity ctx)
    (Circuit.forRange active fun bit =>
      QuditShift.resetCircuit (ports.wires bit)
        (QubitReadouts.outputAt _ (ports.qubits bit) output)
        (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
        BitWord.model services false))

/-- Instantiate that genuine primitive with the original real retained ports and cell zero. -/
private def retainedWindowReset {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
    (totalBits start : Nat) (within : start + (highRemaining + lowWidth + 1) ≤ totalBits)
    (services : ClassicalOracleModel) :
    Circuit (Call.Control.model services)
      (MeasurementCells.context ctx 2 (2 * totalBits + 1))
      (MeasurementCells.context ctx 2 (2 * totalBits + 1)) := by
  exact (actualWindowResetCode (retainedWindowPorts data totalBits start within)
    (MeasurementCells.reference ctx 2 (2 * totalBits + 1) 0) services)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
