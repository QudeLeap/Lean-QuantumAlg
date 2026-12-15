/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.PointRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Identity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.ProtectedReadTransport

/-! # The scheduled paid Store preserves the original protected point reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype
  raw_fed_bank_partition_blocks raw_fed_measured_window_blocks


private lemma scalar_protected_reads_at_certified_label {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    {scheduled paidRows : Entry → Mask → Store ctx}
    (certified : @ScheduledPaidStoreReadbackWithRows Entry Mask ctx scheduled paidRows)
    (original : Store ctx) (entry : Entry) (mask : Mask)
    (kept : PLift (@ScheduledPathProtectedReads ctx total active ports original
      (paidRows entry mask))) :
    let paid := @ScheduledPaidStoreReadback.paid Entry Mask ctx scheduled certified.val
    @ScheduledPathProtectedReads ctx total active ports original (paid entry mask) := by
  let agrees := @scheduled_paid_readback_with_rows_at Entry Mask ctx scheduled paidRows
    certified entry mask
  exact @scheduled_path_protected_reads_of_store_eq ctx total active ports original
    (paidRows entry mask) _ agrees kept.down

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register)

private def RawFedPathScalarReadCodeAgreement
    (last : Circuit (Call.Control.model services) outer outer true) : Prop :=
  let code := @paid_store_identity_source_code params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment Reference
  @Eq (Circuit (Call.Control.model services) outer outer true) code last

private def scalar_paid_protected_reads_at_geometry :=
  @raw_fed_path_paid_protected_reads params capacity rows high low total before later outer
    bank ports scratch S coordinates services environment spec Reference

variable
    {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : @RawFedPathScalarReadCodeAgreement params capacity rows high low total before later
      outer bank ports scratch S coordinates services environment Reference last)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (mask : ScheduledPathPaidReadMask bank services)

private lemma raw_fed_path_paid_point_protected_reads
    (keys : ScheduledPathResultReadKeys bank ports scratch) :
    let readback := @raw_fed_path_paid_store_readback params capacity rows high low total
      before later outer bank ports scratch S coordinates services environment spec Reference
      History historyFinite state clear last same
    let Entry := ScheduledPathPaidReadEntry outer services History
    let Mask := ScheduledPathPaidReadMask bank services
    let paid := @ScheduledPaidStoreReadback.paid Entry Mask outer _ readback
    @ScheduledPathProtectedReads outer total (seedActiveWidth high low) ports entry.1
      (paid entry mask) := by
  let certify := @raw_fed_paid_readback_identity_certificate params capacity rows high low
    total before later outer bank ports scratch S coordinates services environment spec Reference
  let certified := @certify History historyFinite state clear last same
  let pointReads := @scalar_paid_protected_reads_at_geometry params capacity rows high low total
    before later outer bank ports scratch S coordinates services environment spec Reference
  let kept := @pointReads History historyFinite state clear keys entry mask
  let transfer := @scalar_protected_reads_at_certified_label
    (ScheduledPathPaidReadEntry outer services History) (ScheduledPathPaidReadMask bank services)
    outer total (seedActiveWidth high low) ports
  exact @transfer _ _ certified entry.1 entry mask kept

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
