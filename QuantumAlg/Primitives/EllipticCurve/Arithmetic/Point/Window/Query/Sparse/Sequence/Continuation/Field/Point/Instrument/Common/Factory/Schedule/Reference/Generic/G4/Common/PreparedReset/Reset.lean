/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame

/-! # The bound retained reset preserves all prepared caller reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev retainedCellCount (totalBits : Nat) : Nat :=
  Nat.add (Nat.mul 2 totalBits) 1

private abbrev retainedWindowWidth (high low : Nat) : Nat :=
  Nat.add (Nat.add high low) 1

private lemma retained_reference_write_preserves_original_reads
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {Reference : Register}
    {History : Type} [Fintype History]
    (original : State ctx Reference (model.HiddenState × History)) (count : Nat)
    (index : Fin count) {dimension : ℕ+}
    (output : CWriteRef (MeasurementCells.context ctx 2 count) (.finite dimension))
    (written : output.key = (MeasurementCells.reference ctx 2 count index).key)
    (store : Store (MeasurementCells.context ctx 2 count)) (outcome : Fin dimension)
    (matched : OriginalStoreReads original count store) :
    OriginalStoreReads original count (store.write output (.finite outcome)) := by
  have inputFree {shape : CShape} (old : CInputRef ctx shape) :
      output.key ∉ (MeasurementCells.liftInput 2 old count).storageKeys := fun member =>
    MeasurementCells.reference_not_mem_liftInput 2 old count index (written ▸ member)
  exact original_store_reads_write original count output inputFree store (.finite outcome) matched

private lemma retained_window_offset_support {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits : Nat} {ctx : RuntimeCtx .quantum}
    (bank : Sequence.BankScopeProgramData params capacity rowCount high low ctx)
    (start : Nat) (within : Nat.le (Nat.add start (retainedWindowWidth high low)) totalBits)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {Earlier Current : Type} [Fintype Earlier] [Fintype Current]
    (original : State ctx Reference (services.HiddenState × Earlier))
    (state : State (MeasurementCells.context ctx 2 (retainedCellCount totalBits))
      Reference (services.HiddenState × Current))
    (supported : OffsetSupport (retainWindowBankData bank totalBits)
      (@MeasurementCells.liftInput .quantum ctx (PointEquality.RawPointShape capacity)
        2 offset (retainedCellCount totalBits))
      (OriginalStoreReads (model := Call.Control.model services) (ctx := ctx) (History := Earlier)
        original (retainedCellCount totalBits))
      state) :
    OffsetSupport (retainWindowBankData bank totalBits)
      (@MeasurementCells.liftInput .quantum ctx (PointEquality.RawPointShape capacity)
        2 offset (retainedCellCount totalBits))
      (OriginalStoreReads (model := Call.Control.model services) (ctx := ctx) (History := Earlier)
        original (retainedCellCount totalBits))
      ((retainedWindowReset bank totalBits start within services).execute environment
        Reference state) := by
  let count := retainedCellCount totalBits
  let kept := retainWindowBankData bank totalBits
  let ports := retainedWindowPorts bank totalBits start within
  let scratchIndex : Fin count := 0
  let scratch := MeasurementCells.reference ctx 2 count scratchIndex
  let valid := OriginalStoreReads (model := Call.Control.model services) original count
  have layout (bit : Fin (retainedWindowWidth high low)) :
      ports.wires bit = commonWindowWire kept bit := rfl
  have separate := MeasurementCells.reference_not_mem_liftInput 2 offset count scratchIndex
  have preserves (bit : Fin (retainedWindowWidth high low))
      (store : Store (MeasurementCells.context ctx 2 count))
      (outcome : Fin
        ((MeasurementCells.context ctx 2 count).quantumLayout.wire (ports.wires bit)).dimension)
      (matched : valid store) :
      valid (store.write (resetOutput ports scratch bit) (.finite outcome)) := by
    let output := resetOutput ports scratch bit
    have written : output.key = scratch.key := QubitReadouts.outputAt_key _ _ scratch
    exact retained_reference_write_preserves_original_reads
      (model := Call.Control.model services) original count scratchIndex output written
        store outcome matched
  exact actual_window_reset_offset_support kept (MeasurementCells.liftInput 2 offset count)
    ports scratch services environment Reference state layout separate valid preserves supported

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
