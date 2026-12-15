/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.AdvancePhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.End.Read
import QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Inverse

/-! # The actual sparse arithmetic and inverse return the original paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def paidResultRead {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (store : Store ctx) (position : BitPosition total) :
    CShape.Value (.finite 2) :=
  store.read (.storage (ports.results position).toCStorageRef)

private abbrev phaseOutcomeStore {ctx : RuntimeCtx .quantum} {total : Nat}
    (active : Nat) (ports : Ports ctx total active) (paid : Store ctx) (outcome : Bits active) :
    Store ctx :=
  QuantumFourierTransform.Semiclassical.Window.outcomeStore active ports paid outcome

private lemma exact_paid_phase_record {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (original paid returned : Store ctx)
    (outcome digit : Bits active) (source : Branch total)
    (emitted : returned = phaseOutcomeStore active ports paid outcome)
    (sameReads : ∀ position, paidResultRead ports paid position =
      paidResultRead ports original position)
    (selected : FourierPrefixExtension ports (pairedSourceWord total source ports.stream) digit) :
    RetainedPhaseRecord ports original paid returned outcome digit source := by
  constructor
  · exact emitted
  · intro position _
    exact sameReads position
  · exact selected

private structure PaidPhaseStores {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (outcome : Bits active) where
  paid : Store ctx
  returned : Store ctx
  emitted : returned = phaseOutcomeStore active ports paid outcome

private def PaidPhaseReadAgreement
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx) : Prop :=
  ∀ position, paidResultRead ports stores.paid position = paidResultRead ports original position

private def certify_paid_phase_stores {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome)
    (original : Store ctx) (digit : Bits active) (source : Branch total)
    (preserved : ∀ position, paidResultRead ports stores.paid position =
      paidResultRead ports original position) :=
  let ready := exact_paid_phase_record ports original stores.paid stores.returned outcome digit
    source stores.emitted preserved
  fun selected => PLift.up (ready selected)

/-- The native inverse emits precisely the recorded measured writes. -/
private lemma phase_native_inverse_store
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (services : ClassicalOracleModel)
    (measured : Bits active) (paid : Store ctx) :
    (inverseStoreRecord (operations := BitWord.model) (services := services)
      ports paid measured).1 = phaseOutcomeStore active ports paid measured :=
  @inverseStoreRecord_store ctx total active BitWord.model services ports paid measured

private def actual_paid_phase_record_stores {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (entry : Store outer × (services.HiddenState × History))
    (outcomes : let column := bankTerminalColumnData bank
      CompletePointOutcome column.physical column.source (services := services) ×
        Bits (seedActiveWidth high low)) : PaidPhaseStores ports outcomes.2 :=
  let measured := outcomes.2
  let pack := @PaidPhaseStores.mk outer total _ ports measured
  let inverse := @phase_native_inverse_store outer total _ ports services measured
  let window := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let point := raw_fed_bank_partition_blocks bank ports scratch partition services
    environment spec Reference state clear
  let paid := (point.record entry outcomes.1).1
  let returned := (window.record entry outcomes).1
  pack paid returned (inverse paid)

private abbrev SparsePhaseOutcome {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (total : Nat) (services : ClassicalOracleModel) :=
  let column := bankTerminalColumnData (retainWindowBankData bank total)
  CompletePointOutcome column.physical column.source (services := services) ×
    Bits (seedActiveWidth high low)

section Retained

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (within : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank within state)
    (entry : RetainedReadoutEntry ctx total services History)
    (outcomes : SparsePhaseOutcome bank total services)

private def sparse_paid_phase_stores :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start within
  let scratch := retained_readout_scratch ctx total
  actual_paid_phase_record_stores retained ports scratch coordinates services
    environment spec Reference state clear entry outcomes

end Retained

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
