/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paid.PhaseRecord

/-! # Readback and exact returned Store of the genuinely measured native window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks raw_fed_measured_window_blocks

private structure ReadbackPhaseStores {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (original : Store ctx) (bits : Bits active) where
  records : PaidPhaseStores ports bits
  preserved : PaidPhaseReadAgreement records original

private def phase_can_write_with_actual_reads {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (entry : RetainedReadoutEntry ctx total services History)
    (outcome : SparsePhaseOutcome bank total services) :=
  let ports := retainedWindowPorts bank total start fit
  let stores := sparse_paid_phase_stores bank fit coordinates services environment spec
    Reference state clear entry outcome
  let prior := sparse_paid_phase_reads_in_window bank fit coordinates services environment spec
    Reference state clear entry outcome
  let reading : @PaidPhaseReadAgreement (RetainedReadoutCtx ctx total) total
      (seedActiveWidth high low) ports outcome.2 stores entry.1 := by
    unfold PaidPhaseReadAgreement paidResultRead
    exact prior.down
  @ReadbackPhaseStores.mk (RetainedReadoutCtx ctx total) total (seedActiveWidth high low)
    ports entry.1 outcome.2 stores reading

private def align_native_egress_readback
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {original : Store ctx} {bits : Bits active}
    (readback : ReadbackPhaseStores ports original bits)
    {actual raw : Store ctx} (kept : PLift (actual = raw))
    (aligned : raw = readback.records.returned) :
    PLift (actual = readback.records.returned) :=
  PLift.up (kept.down.trans aligned)

/-- The actual returned Store in the readback certificate. -/
private def phase_readback_returned_store {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {original : Store ctx} {bits : Bits active}
    (reading : ReadbackPhaseStores ports original bits) : Store ctx :=
  reading.records.returned

private lemma phase_readback_return_equation {params : Arithmetic.Sparse.Parameters}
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
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :
    let retained := retainWindowBankData bank total
    let ports := retainedWindowPorts bank total start fit
    let scratch := retained_readout_scratch ctx total
    let window := raw_fed_measured_window_blocks retained ports scratch coordinates services
      environment spec Reference state clear
    let reading := phase_can_write_with_actual_reads bank fit coordinates services environment
      spec Reference state clear entry mask
    (window.record entry mask).1 = phase_readback_returned_store reading := by
  dsimp only [phase_readback_returned_store, phase_can_write_with_actual_reads,
    sparse_paid_phase_stores, actual_paid_phase_record_stores]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
