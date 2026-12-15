/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Write.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections

/-! # Transport the actual readout write trace at symbolic physical widths -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks

private lemma readout_trace_on_returned_store {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active} {prior actual : Store ctx}
    {bits : Bits active} (readback : ReadbackPhaseStores ports prior bits)
    (same : actual = readback.records.returned) :
    WindowWriteTrace (Index := Unit) (width := fun _ => active)
      (fun _ => writtenReadoutCoordinate ports) ports.results prior actual [()] (bits, ()) := by
  subst actual
  exact written_readout_protection ports prior readback.records.paid readback.records.returned bits
    readback.records.emitted
    (fun position => congrArg CShape.Value.toFin (readback.preserved position))

private def ReadoutTraceForRecords {Entry Mask : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (prior : Entry → Store ctx) (returned : Entry → Mask → Store ctx)
    (digit : Mask → Bits active) : Prop :=
  ∀ entry mask, WindowWriteTrace (Index := Unit) (width := fun _ => active)
    (fun _ => writtenReadoutCoordinate ports) ports.results (prior entry) (returned entry mask)
    [()] (digit mask, ())

private lemma readout_traces_from_records {Entry Mask : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (prior : Entry → Store ctx) (returned : Entry → Mask → Store ctx)
    (digit : Mask → Bits active)
    (readback : ∀ entry mask, ReadbackPhaseStores ports (prior entry) (digit mask))
    (agrees : ∀ entry mask, returned entry mask = (readback entry mask).records.returned) :
    ReadoutTraceForRecords ports prior returned digit := by
  intro entry mask
  exact readout_trace_on_returned_store (readback entry mask) (agrees entry mask)

private def aligned_readout_store {Entry Extra Mask : Type} {outer : RuntimeCtx .quantum}
    [Fintype Entry] [Fintype (Store outer × Extra)] [Fintype Mask] {R : Register}
    {first : ExecutionState Entry R} {last : ExecutionState (Store outer × Extra) R}
    (actual : AlignedMeasuredColumn (Outcome := Mask) first last)
    (entry : Entry) (mask : Mask) : Store outer :=
  (actual.kernel.record entry mask).1

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    {last : Circuit (Call.Control.model services) (RetainedReadoutCtx ctx total)
      (RetainedReadoutCtx ctx total) true}
    (same : (rawFedSourceHead (retainWindowBankData bank total)
      (retainedWindowPorts bank total start fit) (retained_readout_scratch ctx total)
      coordinates services environment Reference).code = last)

private def symbolic_aligned_readout_record
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) : Store (RetainedReadoutCtx ctx total) :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let actual := retype_raw_fed_aligned_kernel retained ports scratch coordinates services
    environment spec Reference state clear same
  aligned_readout_store actual entry mask

private def SymbolicAlignedReadoutTrace : Prop :=
  let outer := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let Entry := RetainedReadoutEntry ctx total services History
  let Mask := SparsePhaseOutcome bank total services
  let record := symbolic_aligned_readout_record bank fit coordinates services environment spec
    Reference state clear same
  @ReadoutTraceForRecords Entry Mask outer total (seedActiveWidth high low)
    ports Prod.fst record Prod.snd

private lemma symbolic_aligned_readout_trace :
    SymbolicAlignedReadoutTrace bank fit coordinates services environment spec Reference state
      clear same := by
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let retained := retainWindowBankData bank total
  let project := raw_fed_aligned_projections retained ports scratch coordinates services
    environment spec Reference state clear same
  let readback := phase_can_write_with_actual_reads bank fit coordinates services environment
    spec Reference state clear
  let release := phase_readback_return_equation bank fit coordinates services environment spec
    Reference state clear
  refine readout_traces_from_records ports _ _ _ readback ?_
  intro entry mask
  let certified := readback entry mask
  let retagged := (project entry mask).2
  exact (align_native_egress_readback certified retagged (release entry mask)).down

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
