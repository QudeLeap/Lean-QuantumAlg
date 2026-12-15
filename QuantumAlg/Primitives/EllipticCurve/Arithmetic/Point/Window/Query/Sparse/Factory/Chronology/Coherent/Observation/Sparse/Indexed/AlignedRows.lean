/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.ReadbackRows

/-! # The actual chronological measured Store carries every remaining paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel raw_fed_measured_window_blocks
  raw_fed_bank_partition_blocks divisionInputShape

private def RetainedIndexedRowState (ctx : RuntimeCtx .quantum) (total : Nat)
    (Reference : Register) (services : ClassicalOracleModel) (History : Type)
    [historyFinite : Fintype History] : Type :=
  @State .quantum (RetainedReadoutCtx ctx total) Reference (services.HiddenState × History)
    (@instFintypeProd services.HiddenState History
      (ClassicalOracleModel.stateFintype services) historyFinite)

private def RetainedIndexedRowClear {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) (Ref : Register)
    (services : ClassicalOracleModel) {History : Type} [Fintype History]
    (state : RetainedIndexedRowState ctx total Ref services History) : Prop :=
  RetainedReadoutClear bank fit state

private def RetainedIndexedRowCircuit (ctx : RuntimeCtx .quantum) (total : Nat)
    (services : ClassicalOracleModel) : Type 1 :=
  Circuit (Call.Control.model services) (RetainedReadoutCtx ctx total)
    (RetainedReadoutCtx ctx total) true

private def RetainedIndexedRowCodeAgrees {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (last : RetainedIndexedRowCircuit ctx total services) : Prop :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  (rawFedSourceHead retained ports scratch coordinates services environment Reference).code =
    last

private def retained_indexed_row_reference (S Reference : Register) : Register :=
  Register.prod S Reference

/-- Keep the raw store fixed by the certified readback before using the measured projection. -/
private def projected_paid_reads {Store Row Value : Type}
    (read : Row → Store → Value) (before : Store) {raw : Store}
    (paid : PaidReadbackReturn read before raw) {actual : Store}
    (projection : PLift (actual = raw)) : ReturnedPaidReads read before :=
  retag_paid_readback_certificate projection.down paid

private structure RetaggedPhaseObservations (ctx : RuntimeCtx .quantum) (R : Register) where
  raw : HilbertOperator R
  actual : HilbertOperator R
  rawStore : Store ctx
  returned : Store ctx
  sameOperator : actual = raw
  sameStore : returned = rawStore

private def phase_observations_of_equalities {ctx : RuntimeCtx .quantum} {R : Register}
    {raw actual : HilbertOperator R} {rawStore returned : Store ctx}
    (sameOperator : PLift (actual = raw)) (sameStore : PLift (returned = rawStore)) :
    RetaggedPhaseObservations ctx R :=
  @RetaggedPhaseObservations.mk ctx R raw actual rawStore returned sameOperator.down sameStore.down

section RetainedIndexedRows

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]

private def RetainedIndexedRowsAtEntry {Row : Type} (choose : Row → ChosenDivisionRead bank total)
    (entry : RetainedReadoutEntry ctx total services History) : Type :=
  let read := @retained_aligned_paid_read params capacity rows high low ctx bank total Row choose
  @ReturnedPaidReads (RetainedAlignedReadbackStore ctx total) Row
    (CShape.Value (divisionInputShape capacity)) read entry.1

variable
    (state : @RetainedIndexedRowState ctx total (retained_indexed_row_reference S Reference)
      services History historyFinite)
    (clear : @RetainedIndexedRowClear params capacity rows high low total start ctx bank fit
      (retained_indexed_row_reference S Reference) services History historyFinite state)

private def retained_indexed_raw_store_at
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) : RetainedAlignedReadbackStore ctx total :=
  let outer := RetainedReadoutCtx ctx total
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let window := @raw_fed_measured_window_blocks params capacity rows high low total before later
    outer retained ports scratch S coordinates services environment spec Reference History
    historyFinite state clear
  (window.record entry mask).1

private def retained_indexed_readback {Row : Type}
    (choose : Row → ChosenDivisionRead bank total)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :
    let read := @retained_aligned_paid_read params capacity rows high low ctx bank total Row choose
    let raw := @retained_indexed_raw_store_at params capacity rows high low total start before
      later ctx bank fit S coordinates services environment spec Reference History historyFinite
      state clear entry mask
    PaidReadbackReturn read entry.1 raw :=
  @chosen_readback_certificate_at params capacity rows high low total start before later ctx
    bank fit S coordinates services environment spec Reference History historyFinite state
    clear Row choose entry mask

variable {last : RetainedIndexedRowCircuit ctx total services}
    (same : RetainedIndexedRowCodeAgrees bank fit coordinates services environment Reference last)

private def retained_indexed_store_projection :=
  @aligned_readback_projections params capacity rows high low total start before later ctx
    bank fit S coordinates services environment spec Reference History historyFinite state
    clear last same

/-- Reattach the original row certificate to its measured Store at a fixed physical cut. -/
private def aligned_rows_of_retained_bank {Row : Type}
    (choose : Row → ChosenDivisionRead bank total)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :
    RetainedIndexedRowsAtEntry bank services choose entry :=
  let read := @retained_aligned_paid_read params capacity rows high low ctx bank total Row choose
  let paid := @retained_indexed_readback params capacity rows high low total start before later
    ctx bank fit S coordinates services environment spec Reference History historyFinite state
    clear Row choose entry mask
  let projected := @retained_indexed_store_projection params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference
    History historyFinite state clear last same entry mask
  @projected_paid_reads (RetainedAlignedReadbackStore ctx total) Row
    (CShape.Value (divisionInputShape capacity)) read entry.1 _ paid _ projected.2

/-- Observe the actual operator and returned Store at one measured label. -/
private abbrev retained_indexed_observation_at
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :=
  let projected := @retained_indexed_store_projection params capacity rows high low total start
    before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear last same entry mask
  @phase_observations_of_equalities (RetainedReadoutCtx ctx total) _ _ _ _ _
    projected.1 projected.2

end RetainedIndexedRows

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
