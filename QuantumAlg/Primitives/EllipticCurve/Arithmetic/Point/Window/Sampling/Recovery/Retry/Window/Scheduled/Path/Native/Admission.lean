/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.AdmittedHead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Row.Guard

/-! # The original paid retry entry satisfies the native action domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve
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

private def retry_scheduled_native_domain_of_paid_row
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial data.position) :
    (allowed : RetryEntryLegal base capacity scalarWidth empty params within odd nontrivial
      services data entry) →
    PLift (@RetryNativeActionDomain base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external entry) :=
  @retry_native_marked_paid_head_domain base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external
    entry free

private def retry_scheduled_native_domain_of_paid_operand
    (paidFree : PLift (RetryNativePaidOperandResetFree base capacity scalarWidth empty params
      within odd nontrivial data.position))
    (allowed : RetryEntryLegal base capacity scalarWidth empty params within odd nontrivial
      services data entry) :
    PLift (@RetryNativeActionDomain base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external entry) :=
  let free := retry_head_read_free_of_paid_operand base capacity scalarWidth empty params within
    odd nontrivial data.position paidFree
  @retry_scheduled_native_domain_of_paid_row base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external
    entry free.down allowed

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
