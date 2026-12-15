/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.EgressAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paid.PhaseRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks

/-! # Bind the actual paid measured mask to its affine phase data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  bank_source_basis measuredWindowScalar

private def paid_affine_data_from_phase_store
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (geometry : AffinePhaseGeometry ports Reference) {measured : Bits active}
    (original : Store ctx) (stores : PaidPhaseStores ports measured)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (phase : PLift (RetainedPhaseRecord ports original stores.paid stores.returned measured
      geometry.chosen geometry.source)) : PaidAffinePhaseData ports Reference :=
  @PaidAffinePhaseData.mk ctx total active ports Reference operator original stores.paid
    stores.returned measured geometry.chosen geometry.source geometry.initial geometry.final
    geometry.amplitude geometry.lengths phase.down

private def measured_record_operator {Entry Returned Outcome : Type}
    [Fintype Entry] [Fintype Returned] [Fintype Outcome] {R : Register}
    {state : ExecutionState Entry R} (blocks : MeasuredColumnBlocks Entry Returned Outcome state) :
    Entry → Outcome → HilbertOperator R :=
  blocks.operator

private abbrev AffinePhaseSelection
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active) :=
  Σ source : QuantumAlg.EllipticCurve.FullRange.Branch total,
    {digit : Bits active // FourierPrefixExtension ports
      (pairedSourceWord total source ports.stream) digit}

private def affine_phase_selection {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry ports (Register.prod sourceRegister reference)) :
    AffinePhaseSelection ports :=
  ⟨geometry.source, geometry.chosen, geometry.chosenPrefix⟩

private def retained_affine_phase_selection {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total)
    (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (Register.prod sourceRegister reference)) :
    AffinePhaseSelection (retainedWindowPorts bank total start fit) :=
  let ports := retainedWindowPorts bank total start fit
  @affine_phase_selection (RetainedReadoutCtx ctx total) total (seedActiveWidth high low)
    ports sourceRegister reference geometry

private def selected_affine_phase_prefix
    {ctx : RuntimeCtx .quantum} {total active : Nat} {ports : Ports ctx total active}
    (selected : AffinePhaseSelection ports) :
    PLift (FourierPrefixExtension ports (pairedSourceWord total selected.1 ports.stream)
      selected.2.1) :=
  PLift.up selected.2.2

private def apply_phase_prefix {Prefix : Prop} {Result : Type}
    (chosen : PLift Prefix) (record : Prefix → Result) : Result :=
  record chosen.down

private def paid_affine_mask_record {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (S.prod Reference)) :=
  let ports := retainedWindowPorts bank total start fit
  let select := @retained_affine_phase_selection params capacity rows high low total start ctx
    bank fit S Reference
  let selected := select geometry
  let chosen := @selected_affine_phase_prefix (RetainedReadoutCtx ctx total) total
    (seedActiveWidth high low) ports selected
  let source := selected.1
  let digit := selected.2.1
  let measured := @sparse_window_actual_phase_record params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear
  let witness := measured source digit
  fun entry mask => apply_phase_prefix chosen (witness entry mask)

private abbrev PaidAffineMaskBuilder {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (geometry : AffinePhaseGeometry ports Reference) (Result : Type) :=
  ∀ {measured : Bits active} (original : Store ctx) (stores : PaidPhaseStores ports measured),
    HilbertOperator (ctx.register.prod Reference) →
    PLift (RetainedPhaseRecord ports original stores.paid stores.returned measured
      geometry.chosen geometry.source) → Result

private abbrev PairedPaidAffineMaskBuilder {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry ports (Register.prod sourceRegister reference))
    (Result : Type) :=
  @PaidAffineMaskBuilder ctx total active ports (Register.prod sourceRegister reference) geometry
    Result

private def apply_paired_paid_affine_builder
    {ctx : RuntimeCtx .quantum} {total active : Nat} {ports : Ports ctx total active}
    (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry ports (Register.prod sourceRegister reference))
    {Result : Type}
    (combine : PairedPaidAffineMaskBuilder ports sourceRegister reference geometry Result)
    {measured : Bits active} (original : Store ctx) (stores : PaidPhaseStores ports measured)
    (operator : HilbertOperator (ctx.register.prod (Register.prod sourceRegister reference)))
    (record : PLift (RetainedPhaseRecord ports original stores.paid stores.returned measured
      geometry.chosen geometry.source)) : Result :=
  @combine measured original stores operator record

private def paid_affine_payload_from_rows
    {ctx : RuntimeCtx .quantum} {total active : Nat} {ports : Ports ctx total active}
    (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry ports (Register.prod sourceRegister reference))
    {Entry Outcome Result : Type}
    (original : Entry → Store ctx) (measured : Outcome → Bits active)
    (returned : Entry → (outcome : Outcome) → PaidPhaseStores ports (measured outcome))
    (operator : Entry → Outcome →
      HilbertOperator (ctx.register.prod (Register.prod sourceRegister reference)))
    (certificate : ∀ entry outcome,
      PLift (RetainedPhaseRecord ports (original entry) (returned entry outcome).paid
        (returned entry outcome).returned (measured outcome) geometry.chosen geometry.source))
    (combine : PairedPaidAffineMaskBuilder ports sourceRegister reference geometry Result) :
    Entry → Outcome → Result :=
  let build := @apply_paired_paid_affine_builder ctx total active ports sourceRegister
    reference geometry Result combine
  fun entry outcome =>
    @build (measured outcome) (original entry) (returned entry outcome)
      (operator entry outcome) (certificate entry outcome)

private def paid_affine_payload_from_retained_rows {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) (sourceRegister reference : Register)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (Register.prod sourceRegister reference))
    (services : ClassicalOracleModel) (History Result : Type) :=
  let frame : RuntimeCtx .quantum := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let entryType := RetainedReadoutEntry ctx total services History
  let outcomeType := SparsePhaseOutcome bank total services
  let assemble := @paid_affine_payload_from_rows frame total (seedActiveWidth high low)
    ports sourceRegister reference geometry entryType outcomeType Result
  assemble (fun entry => entry.1) (fun outcome => outcome.2)

private abbrev paid_affine_retained_row_operator {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state) :=
  let ports := retainedWindowPorts bank total start fit
  let retained := retainWindowBankData bank total
  let scratch := retained_readout_scratch ctx total
  let source := raw_fed_measured_window_blocks retained ports scratch coordinates services
    environment spec Reference state clear
  measured_record_operator source

private abbrev paid_affine_phase_payload {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (S.prod Reference)) {Result : Type} :=
  let operator := @paid_affine_retained_row_operator params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear
  let returned := @sparse_paid_phase_stores params capacity rows high low total start before later
    ctx bank fit S coordinates services environment spec Reference History historyFinite state clear
  let certificate := @paid_affine_mask_record params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear geometry
  let assemble := @paid_affine_payload_from_retained_rows params capacity rows high low total
    start ctx bank fit S Reference geometry services History Result
  let withStores := assemble returned
  let withOperator := withStores operator
  withOperator certificate


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
