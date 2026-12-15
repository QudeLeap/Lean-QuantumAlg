/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes

/-! # The measured phase observes the very same physical result references after the bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def read_result_cell {ctx : RuntimeCtx .quantum} {total : Nat}
    (references : BitPosition total → CWriteRef ctx (.finite 2))
    (store : Store ctx) (position : BitPosition total) :=
  store.read (.storage (references position).toCStorageRef)

private lemma preserved_result_reads_after_alignment {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active)
    (references : BitPosition total → CWriteRef ctx (.finite 2))
    (before paid after : Store ctx)
    (portsEq : ports.results = references) (storeEq : paid = after)
    (same : ∀ position, read_result_cell references after position =
      read_result_cell references before position) :
    ∀ position, paidResultRead ports paid position = paidResultRead ports before position := by
  subst paid
  intro position
  change read_result_cell ports.results after position =
    read_result_cell ports.results before position
  rw [portsEq]
  exact same position

private def sparse_phase_bank_record_store {params : Arithmetic.Sparse.Parameters}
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
    (outcomes : SparsePhaseOutcome bank total services) : Store (RetainedReadoutCtx ctx total) :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let point := raw_fed_bank_partition_blocks retained ports scratch digits services
    environment spec Reference state clear
  (point.record entry outcomes.1).1

private def sparse_paid_phase_matches_bank_store {params : Arithmetic.Sparse.Parameters}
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
    (outcomes : SparsePhaseOutcome bank total services) :=
  let paid := sparse_paid_phase_stores bank fit coordinates services environment spec Reference
    state clear entry outcomes
  let bankStore := sparse_phase_bank_record_store bank fit coordinates services environment
    spec Reference state clear entry outcomes
  PLift.up (show paid.paid = bankStore by
    simp only [paid, bankStore, sparse_paid_phase_stores, actual_paid_phase_record_stores,
      sparse_phase_bank_record_store])

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
