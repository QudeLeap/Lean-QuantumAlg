/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.ResultRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Record.Agreement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Identity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.OperatorReadback

/-! # The native operator, paid Store and write on one abstract raw-fed record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def native_record_pointwise_equality {Entry Mask Result : Type}
    {first last : Entry → Mask → Result} (same : first = last) (entry : Entry) (mask : Mask) :
    PLift (first entry mask = last entry mask) :=
  PLift.up (congrFun (congrFun same entry) mask)

private def assemble_native_record_agreement {ctx : RuntimeCtx .quantum} {R : Register}
    {Entry Mask : Type} {raw native : Entry → Mask → HilbertOperator R}
    {scheduledPaid nativePaid written expected : Store ctx}
    (operators : raw = native) (entry : Entry) (mask : Mask)
    (samePaid : PLift (scheduledPaid = nativePaid)) (sameWrite : PLift (written = expected)) :
    PLift (ScheduledPathNativeRecordAgreement (raw entry mask) (native entry mask)
      scheduledPaid nativePaid written expected) :=
  let operator := @native_record_pointwise_equality Entry Mask (HilbertOperator R)
    raw native operators entry mask
  let agreement := @ScheduledPathNativeRecordAgreement.mk ctx R (raw entry mask)
    (native entry mask) scheduledPaid nativePaid written expected
    operator.down samePaid.down sameWrite.down
  @PLift.up _ agreement

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register)

private def RawFedPathAssemblyCodeAgreement
    (last : Circuit (Call.Control.model services) outer outer true) : Prop :=
  let code := @paid_store_identity_source_code params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment Reference
  @Eq (Circuit (Call.Control.model services) outer outer true) code last

private def native_record_assembly_at_labels (History : Type) :=
  let Entry := ScheduledPathPaidReadEntry outer services History
  let Mask := ScheduledPathPaidReadMask bank services
  let register := Register.prod outer.register (Register.prod S Reference)
  @assemble_native_record_agreement outer register Entry Mask

private def native_record_write_equality_at_labels :=
  let Mask := ScheduledPathPaidReadMask bank services
  @native_record_pointwise_equality (Store outer) Mask (Store outer)

private lemma raw_paid_store_write_at_mask_eq_outcome_store
    (paid : Store outer) (mask : RawPaidStoreMask bank services) :
    @Eq (Store outer)
      (@raw_paid_store_write params capacity rows high low total outer bank ports services
        paid mask)
      (@phaseOutcomeStore outer total (seedActiveWidth high low) ports paid mask.2) := by
  unfold raw_paid_store_write
  exact @Eq.refl (Store outer)
    (@phaseOutcomeStore outer total (seedActiveWidth high low) ports paid mask.2)

private lemma raw_paid_store_write_eq_outcome_store :
    let Mask := RawPaidStoreMask bank services
    @Eq (Store outer → Mask → Store outer)
      (@raw_paid_store_write params capacity rows high low total outer bank ports services)
      (fun paid mask => outcomeStore (seedActiveWidth high low) ports paid mask.2) := by
  funext paid mask
  exact @raw_paid_store_write_at_mask_eq_outcome_store params capacity rows high low total outer
    bank ports services paid mask

variable {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : @RawFedPathAssemblyCodeAgreement params capacity rows high low total before later
      outer bank ports scratch S coordinates services environment Reference last)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (mask : ScheduledPathPaidReadMask bank services)

-- The writer equality reduces through the readback constructors to the pointwise outcome.
private lemma raw_fed_path_record_write_eq :
    let readback := @raw_fed_path_paid_store_readback params capacity rows high low total
      before later outer bank ports scratch S coordinates services environment spec Reference
      History historyFinite state clear last same
    let write := @ScheduledPaidStoreReadback.writeOutcome
      (ScheduledPathPaidReadEntry outer services History)
      (ScheduledPathPaidReadMask bank services) outer _ readback
    @Eq (Store outer → ScheduledPathPaidReadMask bank services → Store outer) write
      (fun paid mask => outcomeStore (seedActiveWidth high low) ports paid mask.2) := by
  dsimp only [raw_fed_path_paid_store_readback, certified_raw_paid_store_readback_at_geometry,
    raw_fed_path_paid_store_readback_with_rows, make_scheduled_paid_store_readback_with_rows]
  exact @raw_paid_store_write_eq_outcome_store params capacity rows high low total outer
    bank ports services

private def raw_fed_path_native_record_agreement :=
  let assemble := @native_record_assembly_at_labels params capacity rows high low outer
    bank S services Reference History
  let operators := @raw_fed_path_operator_reads_measured_blocks params capacity rows high low
    total before later outer bank ports scratch S coordinates services environment spec Reference
    History historyFinite state clear last same
  let atLabel := @paid_store_readback_at_measured_label params capacity rows high low outer
    bank services History
  let certified := @raw_fed_paid_readback_identity_certificate params capacity rows high low
    total before later outer bank ports scratch S coordinates services environment spec Reference
    History historyFinite state clear last same
  let samePaid := @atLabel _ _ certified entry mask
  let readback := @raw_fed_path_paid_store_readback params capacity rows high low total
    before later outer bank ports scratch S coordinates services environment spec Reference
    History historyFinite state clear last same
  let paid := @ScheduledPaidStoreReadback.paid (ScheduledPathPaidReadEntry outer services History)
    (ScheduledPathPaidReadMask bank services) outer _ readback entry mask
  let writeAtLabels := @native_record_write_equality_at_labels params capacity rows high low outer
    bank services
  let writes := @raw_fed_path_record_write_eq params capacity rows high low total
    before later outer bank ports scratch S coordinates services environment spec Reference
    History historyFinite state clear last same
  let sameWrite := @writeAtLabels _ _ writes paid mask
  @assemble _ _ paid _ _ _ operators entry mask samePaid sameWrite

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
