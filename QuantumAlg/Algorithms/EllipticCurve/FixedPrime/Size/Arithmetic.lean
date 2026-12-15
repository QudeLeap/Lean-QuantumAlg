/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Call
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size.Horner
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Size.Inversion
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Bound

/-! # A single decomposition for both measured operations at every admissible word width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

open Execution MAU.Inversion.SharedEEA.Scanned

noncomputable section

/-- The two calls use the same forward and inverse EEA allowances and one saved product.
The seven-node difference includes the extra placement in the reused forward direction. -/
def arithmeticSize (capacity eea product : Nat) (kind : Kind) : Nat :=
  (match kind with | .division => 1210 | .multiplication => 1203) +
    40 * capacity + 3 * eea + 4 * product

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- A tighter independent EEA or multiplication estimate propagates through the original call. -/
lemma arithmetic_size_of_bounds (kind : Kind) {eea product : Nat}
    (inversion : (ControlledParallel.program (Arithmetic.Sparse.modulus params)
      physical.nontrivial).size ≤ eea)
    (multiplication : Sparse.Parameters.productSize params physical.odd ≤ product) :
    (physical.code (services := services) kind).size ≤
      arithmeticSize capacity eea product kind := by
  have backward := physical.backward_child_size_le (services := services)
  have save := physical.selected_save_size (services := services) kind
  have phase := physical.selected_phase_size (services := services) kind
  have reverse := physical.selected_phase_reverse_size_le (services := services) kind
  have swapSize := Swap.window_swap_static_size capacity
  have transfer := transfer_word_static_bound physical.width physical.widthBound
  rw [Sparse.Parameters.code]
  unfold arithmeticSize
  cases kind with
  | division =>
    have normal := physical.normal_child_size (services := services)
    rw [division_static_size]
    simp only [controlled, Control.controlled_transfer_body_size, reset_static_size,
      phase_static_size, swap_static_size, Sparse.Parameters.children]
    omega
  | multiplication =>
    have forward := physical.forward_child_size (services := services)
    rw [multiplication_static_size]
    simp only [controlled, Control.controlled_transfer_body_size, reset_static_size,
      phase_static_size, swap_static_size, Sparse.Parameters.children]
    omega

def generatedSize (params : Arithmetic.Sparse.Parameters) (capacity : Nat)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1) (kind : Kind) : Nat :=
  arithmeticSize capacity
    (ControlledParallel.syntaxLimit (Arithmetic.Sparse.modulus params) nontrivial)
    (Sparse.Parameters.productSize params odd) kind

lemma generated_size_le (kind : Kind) :
    (physical.code (services := services) kind).size ≤
      generatedSize params capacity physical.nontrivial physical.odd kind :=
  arithmetic_size_of_bounds physical kind (ControlledParallel.program_size_le _ _) le_rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
