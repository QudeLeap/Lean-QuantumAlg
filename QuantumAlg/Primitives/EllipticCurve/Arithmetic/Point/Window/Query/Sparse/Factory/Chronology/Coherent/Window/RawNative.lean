/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.JoinAction

/-! # Exact measured semantics at the native head's own affine input ket -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev AffinePointNativeRecord {outer : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (History : Type) :=
  Prod (Store outer) (Prod services.HiddenState History)

private abbrev AffinePointNativeOutcome {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) :=
  let column := bankTerminalColumnData bank
  CompletePointOutcome column.physical column.source (services := services)

private def actual_window_native_measure
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let scope := paid_inserted_frame_register (outer := outer) (capacity := capacity)
    (high := high) (low := low) services (S.prod Reference)
  complete_measured_column_of_paid_point bank ports scratch coordinates services
    environment spec Reference state clear scope

/-- Supply the retained head proof to a measured column at its fixed fed label. -/
private def measured_column_with_head {Label : Type}
    {Head Arithmetic Measured : Label → Prop}
    (column : ∀ label, Head label → Arithmetic label → PLift (Measured label))
    (fed : Label) (head : PLift (Head fed)) : Arithmetic fed → PLift (Measured fed) :=
  column fed head.down

/-- The pointwise arithmetic premise and measured conclusion at one fed label. -/
private structure AffinePointNativeMeasure (Entry Outcome Readout : Type) where
  arithmetic : Entry → Outcome → Prop
  measured : Entry → Outcome → Readout → Prop
  prove : ∀ entry outcome readout, arithmetic entry outcome → PLift (measured entry outcome readout)

/-- Fix the actual fed label and consume its head before returning the measured proof. -/
private def fix_affine_measure_head {Entry Outcome Readout Label : Type}
    {Head : Label → Prop} {Arithmetic : Entry → Outcome → Label → Prop}
    {Measured : Entry → Outcome → Readout → Label → Prop}
    (column : ∀ entry outcome readout label,
      Head label → Arithmetic entry outcome label → PLift (Measured entry outcome readout label))
    (fed : Label) (head : PLift (Head fed)) : AffinePointNativeMeasure Entry Outcome Readout where
  arithmetic entry outcome := Arithmetic entry outcome fed
  measured entry outcome readout := Measured entry outcome readout fed
  prove entry outcome readout := measured_column_with_head (column entry outcome readout) fed head

/-- The measured row, with its retained-head premise indexed by the fed label. -/
private structure AffinePointNativeRows (Entry Outcome Readout Label : Type) where
  head : Label → Prop
  arithmetic : Entry → Outcome → Label → Prop
  measured : Entry → Outcome → Readout → Label → Prop
  receive : ∀ entry outcome readout label, head label → arithmetic entry outcome label →
    PLift (measured entry outcome readout label)

private def capture_affine_native_rows {Entry Outcome Readout Label : Type}
    {Head : Label → Prop} {Arithmetic : Entry → Outcome → Label → Prop}
    {Measured : Entry → Outcome → Readout → Label → Prop}
    (receive : ∀ entry outcome readout label,
      Head label → Arithmetic entry outcome label → PLift (Measured entry outcome readout label)) :
    AffinePointNativeRows Entry Outcome Readout Label :=
  @AffinePointNativeRows.mk Entry Outcome Readout Label Head Arithmetic Measured receive

private def fix_affine_native_rows_head {Entry Outcome Readout Label : Type}
    (rows : AffinePointNativeRows Entry Outcome Readout Label)
    (fed : Label) (head : PLift (rows.head fed)) : AffinePointNativeMeasure Entry Outcome Readout :=
  fix_affine_measure_head rows.receive fed head

section Affine

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)

private def native_affine_word_labels
    (input numerator : Fin (Nat.pow 2 capacity)) (reference : (S.prod Reference).Index) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let first := bank_source_basis bank (S.prod Reference) (clearedPointLabel input numerator)
    reference
  let fed := fedClearedHeadBasis physical moved digits Reference input numerator reference
  (first, fed)

private def native_affine_word_head
    (input numerator : Fin (Nat.pow 2 capacity)) (reference : (S.prod Reference).Index) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  raw_fed_head_ket bank ports scratch digits services environment spec Reference state clear
    input numerator reference

private def native_affine_point_measure_at
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (outcome : AffinePointNativeOutcome bank services)
    (readout : Bits (seedActiveWidth high low))
    (first : (outer.register.prod (S.prod Reference)).Index)
    (native : PaidNativeIndex outer capacity high low (S.prod Reference)) :=
  let measured := actual_window_native_measure bank ports scratch coordinates services
    environment spec Reference state clear entry outcome readout
  measured first native (Inputs.originalPointWordAmplitude capacity)

-- Keep storage indices abstract while assembling the actual measured column.
attribute [local irreducible] Sampling.Storage.MaskLayout.extra Sampling.Storage.cellCount

private def NativeAffineMeasureAt (History : Type) : Type :=
  let entry : Type := @AffinePointNativeRecord outer services History
  let outcome : Type :=
    @AffinePointNativeOutcome params capacity rowCount high low outer bank services
  let width := seedActiveWidth high low
  let readout : Type := Bits width
  AffinePointNativeMeasure entry outcome readout

private def NativeAffineRowsAt (History Label : Type) : Type :=
  let entry : Type := @AffinePointNativeRecord outer services History
  let outcome : Type :=
    @AffinePointNativeOutcome params capacity rowCount high low outer bank services
  let readout : Type := Bits (seedActiveWidth high low)
  AffinePointNativeRows entry outcome readout Label

/-- Bind the actual measured receiver at its original source and native result labels. -/
private def native_affine_rows_at
    (first : (outer.register.prod (S.prod Reference)).Index)
    (native : PaidNativeIndex outer capacity high low (S.prod Reference)) :
    @NativeAffineRowsAt params capacity rowCount high low outer bank services History
      (PaidNativeIndex outer capacity high low (S.prod Reference)) :=
  let measure := @native_affine_point_measure_at params capacity rowCount high low total
    before later outer bank ports scratch S coordinates services environment spec Reference History
    (inferInstance : Fintype History) state clear
  let entry := @AffinePointNativeRecord outer services History
  let outcome := @AffinePointNativeOutcome params capacity rowCount high low outer bank services
  let readout := Bits (seedActiveWidth high low)
  let label := PaidNativeIndex outer capacity high low (S.prod Reference)
  @capture_affine_native_rows entry outcome readout label _ _ _
    (fun current outcome measuredBits => measure current outcome measuredBits first native)

end Affine

private def native_measured_column_certificate
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index)
    (native : PaidNativeIndex outer capacity high low (S.prod Reference)) :
    AffinePointNativeMeasure (AffinePointNativeRecord (outer := outer) services History)
      (AffinePointNativeOutcome bank services) (Bits (seedActiveWidth high low)) :=
  let labels := native_affine_word_labels bank ports coordinates Reference input numerator
    reference
  let rows := @native_affine_rows_at params capacity rowCount high low total before later outer
    bank ports scratch S coordinates services environment spec Reference History historyFinite
    state clear labels.1 native
  let head := native_affine_word_head bank ports scratch coordinates services environment spec
    Reference state clear input numerator reference
  fix_affine_native_rows_head rows labels.2 head

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
