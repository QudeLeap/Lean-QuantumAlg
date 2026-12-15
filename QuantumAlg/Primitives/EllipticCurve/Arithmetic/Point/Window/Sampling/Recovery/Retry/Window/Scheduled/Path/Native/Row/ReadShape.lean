/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.RowAdmission

/-! # The two typed components of the original retry division read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve

noncomputable section

attribute [local irreducible] retry_affine_bank retry_window_offset_ref

private lemma key_not_read_by_product {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {left right : CShape} (offset : CInputRef ctx left) (operands : CInputRef ctx right)
    (key : StorageKey) (offsetFree : key ∉ offset.storageKeys)
    (operandFree : key ∉ operands.storageKeys) :
    key ∉ ((.product offset operands : CInputRef ctx (.product left right)).storageKeys) := by
  change key ∉ offset.storageKeys ++ operands.storageKeys
  intro present
  exact (List.mem_append.mp present).elim offsetFree operandFree

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def retry_native_paid_operand_read (position : ChronologicalPosition scalarWidth) :
    CInputRef (RetryContext base capacity scalarWidth empty) (divisionOperandShape capacity) :=
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  divisionOperands bank.frame bank.row

private def RetryNativePaidOperandResetFree (position : ChronologicalPosition scalarWidth) : Prop :=
  let scratch := retryResetResult base capacity scalarWidth empty
  let operand := retry_native_paid_operand_read base capacity scalarWidth empty params within
    odd nontrivial position
  scratch.key ∉ operand.storageKeys

private lemma retry_native_division_read_eq_product (position : ChronologicalPosition scalarWidth) :
    retry_window_division_read base capacity scalarWidth empty params within odd
      nontrivial position =
    .product (retry_window_offset_ref base capacity scalarWidth empty)
      (retry_native_paid_operand_read base capacity scalarWidth empty params within odd
        nontrivial position) :=
  rfl

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
