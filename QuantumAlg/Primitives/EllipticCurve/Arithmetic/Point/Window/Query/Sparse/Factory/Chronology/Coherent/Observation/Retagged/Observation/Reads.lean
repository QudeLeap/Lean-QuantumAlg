/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.AlignedRows

/-! # An actual retagged record carries its own proof of retained paid reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel raw_fed_measured_window_blocks
  raw_fed_bank_partition_blocks divisionInputShape

private structure RetaggedObservationWithReads {ctx : RuntimeCtx .quantum} (R : Register)
    {Row Value : Type} (read : Row → Store ctx → Value) (entry : Store ctx) where
  observation : RetaggedPhaseObservations ctx R
  retained : ∀ row, read row observation.returned = read row entry

private def attach_observed_record_reads {ctx : RuntimeCtx .quantum} {R : Register}
    {Row Value : Type} (read : Row → Store ctx → Value) (entry : Store ctx)
    (observation : RetaggedPhaseObservations ctx R) {readback : Store ctx}
    (same : observation.rawStore = readback)
    (retained : ∀ row, read row readback = read row entry) :
    RetaggedObservationWithReads R read entry := by
  have stored : observation.returned = readback := observation.sameStore.trans same
  have preserved (row : Row) : read row observation.returned = read row entry :=
    (congrArg (read row) stored).trans (retained row)
  exact @RetaggedObservationWithReads.mk ctx R Row Value read entry observation preserved

private def attach_aligned_observation_reads {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register} {Row Value : Type}
    (read : Row → Store ctx → Value) (entryStore : Entry → Store ctx)
    {raw actual : Entry → Mask → HilbertOperator R}
    {rawStore returned readback : Entry → Mask → Store ctx}
    (projection : ∀ entry mask,
      PLift (actual entry mask = raw entry mask) ×
        PLift (returned entry mask = rawStore entry mask))
    (same : ∀ entry mask, returned entry mask = readback entry mask)
    (retained : ∀ row entry mask, read row (readback entry mask) = read row (entryStore entry)) :=
  fun entry mask =>
    let projected := projection entry mask
    let observation := phase_observations_of_equalities projected.1 projected.2
    let rawReadback := projected.2.down.symm.trans (same entry mask)
    @attach_observed_record_reads ctx R Row Value read (entryStore entry)
      observation (readback entry mask) rawReadback (fun row => retained row entry mask)

section RetainedBank

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)

variable (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}

variable (historyFinite : Fintype History)

variable
    (state : @RetainedIndexedRowState ctx total (retained_indexed_row_reference S Reference)
      services History historyFinite)
    (clear : @RetainedIndexedRowClear params capacity rows high low total start ctx bank fit
      (retained_indexed_row_reference S Reference) services History historyFinite state)
    {last : RetainedIndexedRowCircuit ctx total services}
    (same : RetainedIndexedRowCodeAgrees bank fit coordinates services environment
      Reference last)

private def retained_bank_observations_with_reads {Row : Type}
    (choose : Row → ChosenDivisionRead bank total)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :=
  let read := @retained_aligned_paid_read params capacity rows high low ctx bank total Row choose
  let observed := @retained_indexed_observation_at params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear last same entry mask
  let paid := @aligned_rows_of_retained_bank params capacity rows high low total start before
    later ctx bank fit S coordinates services environment spec Reference History historyFinite
    state clear last same Row choose entry mask
  @RetaggedObservationWithReads.mk (RetainedReadoutCtx ctx total) _ Row
    (CShape.Value (divisionInputShape capacity)) read entry.1 observed paid.preserved

end RetainedBank

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
