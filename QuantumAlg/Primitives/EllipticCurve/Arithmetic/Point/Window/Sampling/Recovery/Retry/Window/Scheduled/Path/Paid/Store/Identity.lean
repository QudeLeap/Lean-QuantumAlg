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

/-! # The scheduled paid Store is the original pre-inverse point Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def paid_store_identity_source_code {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) : Circuit (Call.Control.model services) outer outer true :=
  let head := @rawFedSourceHead params capacity rows high low total before later outer
    bank ports scratch S coordinates services environment Reference
  @SourceHead.code outer (S.prod Reference) services head

private def raw_fed_paid_readback_identity_certificate :=
  @certified_raw_paid_store_readback_at_geometry

private def ScheduledPaidStorePointwiseProperty {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {scheduled paidRows : Entry → Mask → Store ctx}
    (certified : @ScheduledPaidStoreReadbackWithRows Entry Mask ctx scheduled paidRows) : Prop :=
  ∀ (entry : Entry) (mask : Mask), certified.val.paid entry mask = paidRows entry mask

private def paid_store_readback_pointwise_at_bank {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (services : ClassicalOracleModel) (History : Type) :=
  let Entry := RawPaidStoreEntry outer services History
  let Mask := RawPaidStoreMask bank services
  fun {scheduled paidRows : Entry → Mask → Store outer}
      (certified : @ScheduledPaidStoreReadbackWithRows Entry Mask outer scheduled paidRows) =>
    let proved := @scheduled_paid_readback_with_rows_at Entry Mask outer scheduled paidRows
      certified
    @PLift.up
      (@ScheduledPaidStorePointwiseProperty Entry Mask outer scheduled paidRows certified) proved

private def paid_store_readback_at_measured_label {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (services : ClassicalOracleModel) (History : Type) :=
  let Entry := RawPaidStoreEntry outer services History
  let Mask := RawPaidStoreMask bank services
  let project := @paid_store_readback_pointwise_at_bank params capacity rows high low outer
    bank services History
  fun {scheduled paidRows : Entry → Mask → Store outer}
      (certified : @ScheduledPaidStoreReadbackWithRows Entry Mask outer scheduled paidRows)
      (entry : Entry) (mask : Mask) =>
    let pointwise := @project scheduled paidRows certified
    PLift.up (pointwise.down entry mask)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
