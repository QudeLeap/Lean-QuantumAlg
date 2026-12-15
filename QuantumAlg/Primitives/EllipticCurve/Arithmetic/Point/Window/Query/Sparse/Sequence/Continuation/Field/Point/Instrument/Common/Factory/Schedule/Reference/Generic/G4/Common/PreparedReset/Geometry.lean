/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored.Support
import all QuantumAlg.Components.Encoded.BitGates.MeasuredUncompute.Branch

/-! # The original prepared offset is zero on the same actual window reset wires -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma offsetStream_zero {capacity : Nat} (stream : Fin 2)
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :
    (streamBit capacity stream).get (Window.Source.originalOffsetBlank offset) = false := by
  unfold streamBit
  split_ifs <;> simp only [pointBit_get, Frame.pointControlBit_get, Frame.workBit_get] <;> rfl

private lemma offsetAddress_zero {capacity : Nat} (address : Fin 15)
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :
    (addressBit capacity address).get (Window.Source.originalOffsetBlank offset) = false := by
  have read := addressBit_get capacity address (Window.Source.originalOffsetBlank offset)
  exact read.trans (Nat.zero_testBit (14 - address.val))

private lemma offsetDigit_succ_zero {capacity : Nat} (stream : Fin 2) (width : Nat)
    (limited : width ≤ 15) (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (bit : Fin width) :
    (digitBit capacity stream width limited bit.succ).get
      (Window.Source.originalOffsetBlank offset) = false := by
  have same := congrArg
    (fun digit : EncodedBit (encoding capacity) =>
      digit.get (Window.Source.originalOffsetBlank offset))
    (digitBit_succ capacity stream width limited bit)
  exact same.trans (offsetAddress_zero _ offset)

private lemma offsetDigit_zero {capacity : Nat} (stream : Fin 2) (width : Nat)
    (limited : width ≤ 15) (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (bit : Fin (width + 1)) :
    (digitBit capacity stream width limited bit).get (Window.Source.originalOffsetBlank offset) =
      false :=
  Fin.cases (offsetStream_zero stream offset) (offsetDigit_succ_zero stream width limited offset)
    bit

private lemma placed_bit_zero {ctx : RuntimeCtx .quantum} {capacity : Nat}
    (layout : QubitLayout (encoding capacity).width)
    (same : layout.toQuantum.wires = ctx.quantumLayout.wires)
    (digit : EncodedBit (encoding capacity)) (raw : Raw capacity) (zero : digit.get raw = false) :
    Initialization.Stored.basis layout same raw
      (positionsOfEqualWires layout.toQuantum ctx.quantumLayout same digit.wire) = 0 := by
  let encoded := layout.basisEquiv.symm ((encoding capacity).encode raw)
  apply Fin.ext
  change (basisOfEqualWires layout.toQuantum ctx.quantumLayout same encoded
    (positionsOfEqualWires layout.toQuantum ctx.quantumLayout same digit.wire)).val = 0
  refine (basisOfEqualWires_value layout.toQuantum ctx.quantumLayout same
    encoded digit.wire).trans ?_
  have physical := MeasuredUncompute.physical_get digit layout raw
  rw [zero] at physical
  exact congrArg Fin.val physical

private lemma scratch_read {ctx : RuntimeCtx .quantum} {shape : CShape}
    (cell : CWriteRef ctx (.finite 2)) (input : CInputRef ctx shape)
    (separate : cell.key ∉ input.storageKeys) (dimension : ℕ+) (qubit : dimension = 2)
    (store : Store ctx) (measured : Fin dimension) :
    (store.write (QubitReadouts.outputAt dimension qubit cell) (.finite measured)).read input =
      store.read input := by
  apply Store.read_write_of_not_mem_storageKeys
  exact fun member => separate (QubitReadouts.outputAt_key dimension qubit cell ▸ member)

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth totalBits : Nat} {ctx : RuntimeCtx .quantum}
  (bank : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth ctx)
  (offset : CInputRef ctx (PointEquality.RawPointShape capacity))

private def offsetBasis (store : Store ctx) : ctx.quantumLayout.Basis :=
  Initialization.Stored.basis (QubitLayout.canonical (encoding capacity).width) bank.same
    (Window.Source.originalOffsetBlank (store.read offset))

private lemma offsetBasis_wire_zero (store : Store ctx)
    (bit : Fin (highRemaining + lowWidth + 1)) :
    offsetBasis bank offset store (commonWindowWire bank bit) = 0 := by
  let digit := digitBit capacity bank.stream (highRemaining + lowWidth) bank.bounded bit
  let raw := Window.Source.originalOffsetBlank (store.read offset)
  have zero : digit.get raw = false :=
    offsetDigit_zero bank.stream (highRemaining + lowWidth) bank.bounded (store.read offset) bit
  exact placed_bit_zero (QubitLayout.canonical _) bank.same digit raw zero

private def OffsetSupport (valid : Store ctx → Prop)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) : Prop :=
  Supported valid (offsetBasis bank offset) state

private abbrev resetOutput (ports : Ports ctx totalBits (highRemaining + lowWidth + 1))
    (scratch : CWriteRef ctx (.finite 2)) (bit : Fin (highRemaining + lowWidth + 1)) :
    CWriteRef ctx (.finite (ctx.quantumLayout.wire (ports.wires bit)).dimension) :=
  QubitReadouts.outputAt _ (ports.qubits bit) scratch

private lemma placed_reset_output_label
    (ports : Ports ctx totalBits (highRemaining + lowWidth + 1))
    (scratch : CWriteRef ctx (.finite 2)) (separate : scratch.key ∉ offset.storageKeys)
    (bit : Fin (highRemaining + lowWidth + 1)) (store : Store ctx)
    (outcome : Fin (ctx.quantumLayout.wire (ports.wires bit)).dimension) :
    offsetBasis bank offset (store.write (resetOutput ports scratch bit) (.finite outcome)) =
      offsetBasis bank offset store := by
  unfold offsetBasis
  exact congrArg
    (fun value => Initialization.Stored.basis (QubitLayout.canonical (encoding capacity).width)
      bank.same (Window.Source.originalOffsetBlank value))
    (scratch_read scratch offset separate _ (ports.qubits bit) store outcome)

private lemma basisAt_zero_of_eq (basis : ctx.quantumLayout.Basis)
    (left right : Fin ctx.systemCount) (same : left = right) (zero : basis right = 0) :
    basis left = 0 := by
  subst right
  exact zero

/-- The typed scratch writes preserve the original offset through its real complete reset. -/
private lemma actual_window_reset_offset_support
    (ports : Ports ctx totalBits (highRemaining + lowWidth + 1))
    (scratch : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (wirePosition : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (separate : scratch.key ∉ offset.storageKeys)
    (valid : Store ctx → Prop)
    (preserves : ∀ bit store (outcome : Fin (ctx.quantumLayout.wire (ports.wires bit)).dimension),
      valid store → valid (store.write (resetOutput ports scratch bit)
        (.finite outcome)))
    (supported : OffsetSupport bank offset valid state) :
    OffsetSupport bank offset valid
      ((actualWindowResetCode ports scratch services).execute environment Reference state) := by
  simp only [actualWindowResetCode, Circuit.execute_identity_embed]
  refine range_supported (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (services := services)
    valid (offsetBasis bank offset)
    environment _ ports.wires (resetOutput ports scratch) (fun bit =>
      QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty) ?_ preserves ?_ state supported
  · intro bit store _
    exact basisAt_zero_of_eq (offsetBasis bank offset store) _ _ (wirePosition bit)
      (offsetBasis_wire_zero bank offset store bit)
  · intro bit store outcome _
    exact placed_reset_output_label bank offset ports scratch separate bit store outcome

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
