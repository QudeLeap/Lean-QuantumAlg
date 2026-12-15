/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Offset.Keys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Row.ReadShape

/-! # Transport the reset-key exclusions to the original paid retry read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve

noncomputable section

attribute [local irreducible] retry_window_offset_ref retry_native_paid_operand_read
attribute [local irreducible] retryResetResult retry_window_division_read

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def retry_head_read_free_of_paid_operand
    (position : ChronologicalPosition scalarWidth)
    (paidFree : PLift (RetryNativePaidOperandResetFree base capacity scalarWidth empty params
      within odd nontrivial position)) :
    PLift (RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial position) := by
  apply PLift.up
  unfold RetryHeadDivisionReadFree
  let reset := retryResetResult base capacity scalarWidth empty
  let offset := retry_window_offset_ref base capacity scalarWidth empty
  let operand := retry_native_paid_operand_read base capacity scalarWidth empty params within odd
    nontrivial position
  let offsetFree := retry_reset_keeps_offset_key base capacity scalarWidth empty
  let combined := key_not_read_by_product offset operand reset.key offsetFree paidFree.down
  let same := retry_native_division_read_eq_product base capacity scalarWidth empty params within
    odd nontrivial position
  let guards := congrArg (fun read => reset.key ∉ read.storageKeys) same
  exact guards.mpr combined

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
