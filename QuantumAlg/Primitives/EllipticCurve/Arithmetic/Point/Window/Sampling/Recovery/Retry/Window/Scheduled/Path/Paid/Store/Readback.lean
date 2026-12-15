/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Projection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores

/-! # Paid Store and retained readout on the actual scheduled retry path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private abbrev ScheduledPaidStoreReadbackWithRows {Entry Outcome : Type}
    {ctx : RuntimeCtx .quantum} (scheduled paidRows : Entry → Outcome → Store ctx) : Type :=
  { readback : ScheduledPaidStoreReadback scheduled // readback.paid = paidRows }

private def make_scheduled_paid_store_readback_with_rows {Entry Outcome : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Outcome → Store ctx}
    (paidRows returned : Entry → Outcome → Store ctx) (write : Store ctx → Outcome → Store ctx)
    (agrees : ∀ entry outcome, scheduled entry outcome = returned entry outcome)
    (emitted : ∀ entry outcome, returned entry outcome = write (paidRows entry outcome) outcome) :
    ScheduledPaidStoreReadbackWithRows scheduled paidRows :=
  let Readback := @ScheduledPaidStoreReadback Entry Outcome ctx scheduled
  let row := @ScheduledPaidStoreReadback.mk Entry Outcome ctx scheduled
    paidRows returned write agrees emitted
  let atPaid := fun (readback : Readback) =>
    @Eq (Entry → Outcome → Store ctx)
      (@ScheduledPaidStoreReadback.paid Entry Outcome ctx scheduled readback) paidRows
  @Subtype.mk Readback atPaid row (@Eq.refl (Entry → Outcome → Store ctx) paidRows)

private lemma scheduled_paid_readback_with_rows_at {Entry Outcome : Type}
    {ctx : RuntimeCtx .quantum} {scheduled paidRows : Entry → Outcome → Store ctx}
    (certified : ScheduledPaidStoreReadbackWithRows scheduled paidRows) :
    ∀ entry outcome, certified.val.paid entry outcome = paidRows entry outcome :=
  fun entry outcome => congrFun (congrFun certified.property entry) outcome

private def paid_rows_of_phase_stores {Entry Point : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active}
    (stores : Entry → (outcome : Point × Bits active) → PaidPhaseStores ports outcome.2) :
    Entry → Point × Bits active → Store ctx :=
  fun entry outcome => (stores entry outcome).paid

private def returned_store_of_phase_stores {Entry Point : Type} {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active}
    (stores : Entry → (outcome : Point × Bits active) → PaidPhaseStores ports outcome.2) :
    Entry → Point × Bits active → Store ctx :=
  fun entry outcome => (stores entry outcome).returned

private abbrev RawPaidStoreMask {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) :=
  let column := bankTerminalColumnData bank
  CompletePointOutcome column.physical column.source (services := services) ×
    Bits (seedActiveWidth high low)

@[instance_reducible]
private def raw_paid_store_mask_finite {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) : Fintype (RawPaidStoreMask bank services) :=
  let column := bankTerminalColumnData bank
  let width := seedActiveWidth high low
  let pointFinite := retry_complete_point_outcome_finite services column.physical column.source
  @instFintypeProd _ (Bits width) pointFinite inferInstance

private abbrev RawPaidStoreEntry (ctx : RuntimeCtx .quantum)
    (services : ClassicalOracleModel) (History : Type) : Type :=
  Store ctx × (services.HiddenState × History)

private abbrev rawPaidStoreRegister (source reference : Register) : Register :=
  Register.prod source reference

private def raw_paid_store_write {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (services : ClassicalOracleModel) :
    Store outer → RawPaidStoreMask bank services → Store outer :=
  fun paid outcome => @phaseOutcomeStore outer total (seedActiveWidth high low) ports
    paid outcome.2

/-- The assembler preserves the supplied returned Store at every entry and outcome. -/
private lemma scheduled_paid_readback_assembled_returned_at {Entry Outcome : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Outcome → Store ctx}
    (paidRows returned : Entry → Outcome → Store ctx) (write : Store ctx → Outcome → Store ctx)
    (agrees : ∀ entry outcome, scheduled entry outcome = returned entry outcome)
    (emitted : ∀ entry outcome, returned entry outcome = write (paidRows entry outcome) outcome)
    (entry : Entry) (outcome : Outcome) :
    (@make_scheduled_paid_store_readback_with_rows Entry Outcome ctx scheduled
      paidRows returned write agrees emitted).val.returned entry outcome = returned entry outcome :=
  rfl

private structure ScheduledPaidStoreReadbackCertificate {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} (scheduled : Entry → Mask → Store ctx) where
  paidRows : Entry → Mask → Store ctx
  certified : ScheduledPaidStoreReadbackWithRows scheduled paidRows
  returned : Entry → Mask → Store ctx
  returned_eq (entry : Entry) (mask : Mask) :
    certified.val.returned entry mask = returned entry mask

private abbrev make_scheduled_paid_store_readback_certificate {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Mask → Store ctx}
    (paidRows returned : Entry → Mask → Store ctx) (write : Store ctx → Mask → Store ctx)
    (agrees : ∀ entry outcome, scheduled entry outcome = returned entry outcome)
    (emitted : ∀ entry outcome, returned entry outcome = write (paidRows entry outcome) outcome) :
    ScheduledPaidStoreReadbackCertificate scheduled :=
  let readback := @make_scheduled_paid_store_readback_with_rows Entry Mask ctx scheduled
    paidRows returned write agrees emitted
  let pointwise := @scheduled_paid_readback_assembled_returned_at Entry Mask ctx scheduled
    paidRows returned write agrees emitted
  @ScheduledPaidStoreReadbackCertificate.mk Entry Mask ctx scheduled paidRows readback returned
    pointwise

private structure ScheduledPaidStoreReadbackWithReturn {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} (scheduled returned : Entry → Mask → Store ctx) where
  paidRows : Entry → Mask → Store ctx
  certified : ScheduledPaidStoreReadbackWithRows scheduled paidRows
  returned_eq (entry : Entry) (mask : Mask) :
    certified.val.returned entry mask = returned entry mask

private abbrev make_scheduled_paid_store_readback_with_return {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Mask → Store ctx}
    (paidRows returned : Entry → Mask → Store ctx) (write : Store ctx → Mask → Store ctx)
    (agrees : ∀ entry outcome, scheduled entry outcome = returned entry outcome)
    (emitted : ∀ entry outcome, returned entry outcome = write (paidRows entry outcome) outcome) :
    ScheduledPaidStoreReadbackWithReturn scheduled returned :=
  let checked := @make_scheduled_paid_store_readback_certificate Entry Mask ctx scheduled
    paidRows returned write agrees emitted
  @ScheduledPaidStoreReadbackWithReturn.mk Entry Mask ctx scheduled returned paidRows
    checked.certified checked.returned_eq

private abbrev forget_scheduled_paid_return_index {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {scheduled returned : Entry → Mask → Store ctx}
    (readback : ScheduledPaidStoreReadbackWithReturn scheduled returned) :
    ScheduledPaidStoreReadbackCertificate scheduled :=
  @ScheduledPaidStoreReadbackCertificate.mk Entry Mask ctx scheduled readback.paidRows
    readback.certified returned readback.returned_eq

private structure ScheduledReadbackFromPaidPhase {Entry Point : Type}
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (scheduled : Entry → Point × Bits active → Store ctx) where
  phase : Entry → (outcome : Point × Bits active) → PaidPhaseStores ports outcome.2
  readback : ScheduledPaidStoreReadbackWithReturn scheduled
    (@returned_store_of_phase_stores Entry Point ctx total active ports phase)

private abbrev raw_fed_paid_phase_readback {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  let X := rawPaidStoreRegister S Reference
  let Mask := RawPaidStoreMask bank services
  let model := Call.Control.model services
  let finite := raw_paid_store_mask_finite bank services
  let active := seedActiveWidth high low
  let write := @raw_paid_store_write params capacity rowCount high low total outer
    bank ports services
  fun {History : Type} [historyFinite : Fintype History]
      (state : State outer X (services.HiddenState × History))
      (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
      {last : Circuit (Call.Control.model services) outer outer true}
      (same : (rawFedSourceHead bank ports scratch coordinates services environment
        Reference).code = last) =>
    let Entry := RawPaidStoreEntry outer services History
    let scheduledKernel := @retype_raw_fed_path_kernel params capacity rowCount high low total
      before later outer bank ports scratch S coordinates services environment spec Reference
      History historyFinite state clear last same
    let scheduled := @path_kernel_returned_store model outer X History Mask historyFinite finite
      state last scheduledKernel
    let assemble := @make_scheduled_paid_store_readback_with_return Entry Mask outer scheduled
    let raw := @raw_fed_source_path_kernel params capacity rowCount high low total before later
      outer bank ports scratch S coordinates services environment spec Reference History
      historyFinite state clear
    let stores := @actual_paid_phase_record_stores params capacity rowCount high low total before
      later outer bank ports scratch S coordinates services environment spec Reference History
      historyFinite state clear
    let paidRows := @paid_rows_of_phase_stores Entry _ outer total active ports stores
    let returned : Entry → Mask → Store outer :=
      @returned_store_of_phase_stores Entry _ outer total active ports stores
    let agrees := @retype_path_kernel_store model outer X History Mask historyFinite finite
      state _ last same raw
    let emitted := fun (entry : Entry) (outcome : Mask) => (stores entry outcome).emitted
    let readback := assemble paidRows returned write agrees emitted
    @ScheduledReadbackFromPaidPhase.mk Entry _ outer total active ports scheduled stores readback

/-- Recover the native return from the same phase stores and the same measured outcome. -/
private abbrev raw_fed_paid_store_readback_with_return {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  let provider := @raw_fed_paid_phase_readback params capacity rowCount high low total before
    later outer bank ports scratch S coordinates services environment spec Reference
  fun {History : Type} [historyFinite : Fintype History] state clear {last} same =>
    (@provider History historyFinite state clear last same).readback

private abbrev raw_fed_paid_store_readback_certificate {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  let provider := @raw_fed_paid_store_readback_with_return params capacity rowCount high low
    total before later outer bank ports scratch S coordinates services environment spec Reference
  fun {History : Type} [historyFinite : Fintype History] state clear {last} same =>
    let indexed := @provider History historyFinite state clear last same
    @forget_scheduled_paid_return_index (RawPaidStoreEntry outer services History)
      (RawPaidStoreMask bank services) outer _ _ indexed

private def raw_fed_path_paid_store_readback_with_rows {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  let provider := @raw_fed_paid_store_readback_certificate params capacity rowCount high low total
    before later outer bank ports scratch S coordinates services environment spec Reference
  fun {History : Type} [historyFinite : Fintype History] state clear {last} same =>
    (@provider History historyFinite state clear last same).certified

private def indexed_raw_paid_store_readback_at_geometry {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  @raw_fed_paid_store_readback_with_return params capacity rowCount high low total before later
    outer bank ports scratch S coordinates services environment spec Reference

private def certified_raw_paid_store_readback_at_geometry {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  @raw_fed_path_paid_store_readback_with_rows params capacity rowCount high low total before later
    outer bank ports scratch S coordinates services environment spec Reference

private def raw_fed_path_paid_store_readback {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) :=
  let provider := @certified_raw_paid_store_readback_at_geometry params capacity rowCount high
    low total before later outer bank ports scratch S coordinates services environment spec
    Reference
  fun {History : Type} [historyFinite : Fintype History] state clear {last} same =>
    let certified := @provider History historyFinite state clear last same
    certified.val

private abbrev ScheduledReadbackMatchesNativeReturn {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Mask → Store ctx}
    (actual : ScheduledPaidStoreReadback scheduled)
    (native : ScheduledPaidStoreReadbackCertificate scheduled) : Prop :=
  ∀ entry mask, actual.returned entry mask = native.returned entry mask

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)

/-- The actual scheduled Store and its paid write on every original entry and mask. -/
private def retry_scheduled_paid_store_readback_at :
    let scheduled := @retry_scheduled_path_store_at base capacity scalarWidth empty params
      within odd nontrivial services environment spec Reference index History historyFinite state
      clear
    ScheduledPaidStoreReadback scheduled :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  @raw_fed_path_paid_store_readback params capacity _ _ _ total (windowSourceStart position)
    (windowSourceLater position) ctx bank ports scratch (PairedWindowSource total) coordinates
    services environment spec Reference History historyFinite state clear code same

private def retry_scheduled_paid_store_readback_certificate_at :
    let scheduled := @retry_scheduled_path_store_at base capacity scalarWidth empty params
      within odd nontrivial services environment spec Reference index History historyFinite state
      clear
    ScheduledPaidStoreReadbackCertificate scheduled :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  @raw_fed_paid_store_readback_certificate params capacity _ _ _ total (windowSourceStart position)
    (windowSourceLater position) ctx bank ports scratch (PairedWindowSource total) coordinates
    services environment spec Reference History historyFinite state clear code same

/-- The readback returns the native phase Store at the same original entry and mask. -/
private lemma retry_scheduled_paid_readback_returned_at_native_phase :
    let actual := @retry_scheduled_paid_store_readback_at base capacity scalarWidth empty params
      within odd nontrivial services environment spec Reference index History historyFinite state
      clear
    let native := @retry_scheduled_paid_store_readback_certificate_at base capacity scalarWidth
      empty params within odd nontrivial services environment spec Reference index History
      historyFinite state clear
    ScheduledReadbackMatchesNativeReturn actual native :=
  (@retry_scheduled_paid_store_readback_certificate_at base capacity scalarWidth empty params
    within odd nontrivial services environment spec Reference index History historyFinite
    state clear).returned_eq

/-- Fix the actual bank and source geometry before applying the paid readback. -/
private def retry_native_paid_store_readback_geometry_at :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let start : Nat := @Sampling.windowSourceStart total position
  let later : Nat := @Sampling.windowSourceLater total position
  @indexed_raw_paid_store_readback_at_geometry params capacity _ _ _ total start later ctx
    bank ports scratch (PairedWindowSource total) coordinates services environment spec Reference

/-- Apply the indexed readback to the original paid retry state and code. -/
private def retry_native_paid_store_readback_at :=
  let atGeometry := @retry_native_paid_store_readback_geometry_at base capacity
    scalarWidth empty params within odd nontrivial services environment spec
    Reference index
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  @atGeometry History historyFinite state clear code same

private def retry_scheduled_paid_phase_readback_at :
    let scheduled := @retry_scheduled_path_store_at base capacity scalarWidth empty params
      within odd nontrivial services environment spec Reference index History historyFinite state
      clear
    let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
    let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
      position
    ScheduledReadbackFromPaidPhase ports scheduled :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  @raw_fed_paid_phase_readback params capacity _ _ _ total (windowSourceStart position)
    (windowSourceLater position) ctx bank ports scratch (PairedWindowSource total) coordinates
    services environment spec Reference History historyFinite state clear code same


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
