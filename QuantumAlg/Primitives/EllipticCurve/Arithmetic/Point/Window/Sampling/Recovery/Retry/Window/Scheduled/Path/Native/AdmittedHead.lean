/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Head.Marked
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.RowAdmission
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Paid.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports

/-! # The marked native action domain on the certified paid table -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)
  (external : Reference.Index)
  (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History)

private lemma retry_native_domain_of_paid_head_table
    (table : @RetryNativePaidHeadTable base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear entry) :
    @RetryNativeActionDomain base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear external entry := by
  let mark := @marked_retry_head_record base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external entry
  unfold RetryNativePaidHeadTable at table
  dsimp only [RetryNativeActionDomain, native_measure_affine_domain, loaded_actual_affine_domain,
    retry_native_cut_ports, retry_native_cut_coordinates]
  exact (mark table).down

attribute [local irreducible] RetryNativePaidHeadTable RetryNativeActionDomain

private def retry_native_marked_paid_head_domain
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial data.position)
    (allowed : RetryEntryLegal base capacity scalarWidth empty params within odd nontrivial
      services data entry) :
    PLift (@RetryNativeActionDomain base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear external entry) :=
  let table := @retry_native_paid_head_table_at_entry base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data History historyFinite state clear
    entry free allowed
  PLift.up (@retry_native_domain_of_paid_head_table base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data History historyFinite state clear external
    entry table)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
