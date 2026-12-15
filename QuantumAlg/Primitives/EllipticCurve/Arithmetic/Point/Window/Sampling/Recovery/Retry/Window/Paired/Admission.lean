/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ReadProtection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Admission

/-! # A fresh offset and paid row certify the exact scheduled native input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open Sampling (chronologicalIndex)
open Sampling.Recovery (ActualRetryRowsReady signed_retry_operands_domain retry_operands_reset_free)
open Window.Source (rawOffsetDomain)

noncomputable section

attribute [local irreducible] retryWindowData chronologicalIndex retryRawWrite

private lemma retry_native_row_from_paid_reads
    (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel)
    (data : OriginalAffineColumnInputs params w s) {H : Type}
    (entry : PaidHeadInputRecord (RetryContext base w s empty) services H)
    (same : entry.1.read (.storage (retryRawWrite base w s empty).toCStorageRef) = data.offset)
    (rows : ActualRetryRowsReady base w s empty params within odd nontrivial data.witness entry.1) :
    RetryEntryLegal base w s empty params within odd nontrivial services data entry := by
  let index := @chronologicalIndex (Nat.add s 4) data.position
  let read := retry_window_offset_ref base w s empty
  let bank := retryWindowData base w s empty params within odd nontrivial index
  have legal : rawOffsetDomain data.witness (entry.1.read read) := same.symm ▸ data.valid
  exact @signed_retry_operands_domain w s _ (RetryContext base w s empty)
    data.witness index bank.frame bank.row read entry.1 legal (rows data.position)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (data : OriginalAffineColumnInputs params w s)
  {H : Type} [finite : Fintype H]
  (state : ActualPairedRetryState base w s empty services R H)
  (clear : RetryPairedWindowClear base w s empty params within odd nontrivial data.position
    services R state)
  (external : R.Index)
  (entry : PaidHeadInputRecord (RetryContext base w s empty) services H)
  (same : entry.1.read (.storage (retryRawWrite base w s empty).toCStorageRef) = data.offset)
  (rows : ActualRetryRowsReady base w s empty params within odd nontrivial data.witness entry.1)

include same rows in
private lemma retry_native_domain_from_paid_reads :
    @RetryNativeActionDomain base w s empty params within odd nontrivial services environment
      R data H finite state clear external entry :=
  let free := retry_operands_reset_free base w s empty params within odd nontrivial data.position
  let ready := @retry_native_row_from_paid_reads base w s empty params within odd nontrivial
    services data H entry same rows
  let domain := @retry_scheduled_native_domain_of_paid_operand base w s empty params within
    odd nontrivial services environment R data H finite state clear external entry
  (domain (PLift.up free) ready).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
