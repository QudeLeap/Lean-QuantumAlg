/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Protected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes

/-! # The real division inputs of every row are separated from the paid scalar work and readouts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.Modular.NativePower ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma retained_shape_avoids_transported_work
    {ctx : RuntimeCtx .quantum} {capacity rowCount : Nat} {shape : CShape}
    (frame : Outer.Frame ctx capacity rowCount)
    (read : CInputRef ctx shape) (count : Nat)
    (outside : ∀ key ∈ frame.workKeys, key ∉ read.storageKeys)
    (key : StorageKey)
    (written : List.Mem key (frame.transport (windowResultTransport ctx count)).workKeys) :
    ¬List.Mem key (MeasurementCells.liftInput 2 read count).storageKeys := by
  have keys := Outer.Frame.workKeys_transport frame (windowResultTransport ctx count)
  rw [MeasurementCells.liftInput_storageKeys]
  exact outside key (keys ▸ written)

private def retained_division_read_avoids_work {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) (total : Nat)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) (row : Fin rowCount)
    (offsetFree : ∀ key ∈ bank.frame.workKeys, key ∉ offset.storageKeys) :=
  let input := divisionInputs bank.frame offset row
  let original := division_inputs_work_free bank.frame row offset offsetFree
  let separate := retained_shape_avoids_transported_work bank.frame input (2 * total + 1) original
  fun key written => PLift.up (separate key written)

private lemma retained_division_scratch_avoids_read {ctx : RuntimeCtx .quantum}
    {capacity rowCount : Nat} (frame : Outer.Frame ctx capacity rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity))
    (row : Fin rowCount) (total : Nat) :
    (retained_readout_scratch ctx total).key ∉
      (MeasurementCells.liftInput 2 (divisionInputs frame offset row)
        (2 * total + 1)).storageKeys :=
  MeasurementCells.reference_not_mem_liftInput 2 (divisionInputs frame offset row)
    (2 * total + 1) 0

private lemma retained_window_result_avoids_input {ctx : RuntimeCtx .quantum}
    {shape : CShape} {total active : Nat} (input : CInputRef ctx shape)
    (ports : Ports (RetainedReadoutCtx ctx total) total active)
    (fields : ports.results = retainedWindowResults ctx total)
    (bit : Fin active) :
    ¬List.Mem (ports.output bit).key
      (MeasurementCells.liftInput 2 input (2 * total + 1)).storageKeys := by
  let slot := (ports.stream, ports.position bit)
  let result := retainedWindowResults ctx total slot
  have same : ports.output bit = result := congrFun fields slot
  let key := congrArg (fun cell : CWriteRef (RetainedReadoutCtx ctx total) (.finite 2) =>
    cell.key) same
  let index := windowResultIndex total slot
  let separate := MeasurementCells.reference_not_mem_liftInput 2 input _ index
  exact fun present => separate (key ▸ present)

private def retained_division_output_avoids_read {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (within : start + seedActiveWidth high low ≤ total)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) (row : Fin rowCount) :=
  let input := divisionInputs bank.frame offset row
  let ports := retainedWindowPorts bank total start within
  fun bit => PLift.up (retained_window_result_avoids_input input ports rfl bit)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
