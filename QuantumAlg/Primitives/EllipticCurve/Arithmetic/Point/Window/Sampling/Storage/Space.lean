/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage

/-! # Exact storage of a shared feedback mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Storage

noncomputable section

open Execution

private lemma count_mask {n : Nat} (mask : Fin n) (width : Nat) (f : Fin n → Nat)
    (entry : ∀ i, f i + (if i = mask then 1 else 0) = 1 + (if i = mask then width else 0)) :
    (∑ i, f i) + 1 = n + width := by
  have both := congrArg (fun g : Fin n → Nat => ∑ i, g i) (funext entry)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using both

/-- All cells but one carry a single bit. The common packed mask carries the full word. -/
lemma shared_classicalBits (width parity : Nat) :
    ((shapes (.shared width) parity).map (SpacePool.ofShape (kind := .quantum))).sum
      .classicalBits = 2 * width + parity + 1 := by
  let n := cellCount (.shared width) parity
  let mask : Fin n := ⟨width, by change width < width + parity + 2; omega⟩
  have atIndex (i : Fin n) :
      SpacePool.ofShape (kind := .quantum) (cellShape (.shared width) parity i)
          .classicalBits + (if i = mask then 1 else 0) =
        1 + (if i = mask then width else 0) := by
    have test : i = mask ↔ i.val = width := Fin.ext_iff
    simp only [SpacePool.ofShape, cellShape, test]
    split
    · rename_i h
      simp only [ite_eq_right (ne_of_lt h)]
      rfl
    · split
      · simp [CShape.bitWidth, Nat.add_comm]
      · rfl
  have both := count_mask mask width (fun i =>
    SpacePool.ofShape (kind := .quantum) (cellShape (.shared width) parity i) .classicalBits)
    atIndex
  simp only [shapes, List.map_ofFn, List.sum_ofFn, Finset.sum_apply, Function.comp_apply]
  exact Nat.add_right_cancel (both.trans (show n + width = 2 * width + parity + 1 + 1 by
    change width + parity + 2 + width = _
    omega))

lemma shared_quantumSystems (width parity : Nat) (dimension : ℕ+) :
    ((shapes (.shared width) parity).map (SpacePool.ofShape (kind := .quantum))).sum
      (.quantumSystems dimension) = 0 := by
  rw [shapes, List.map_ofFn, List.sum_ofFn, Finset.sum_apply]
  simp only [Function.comp_apply, SpacePool.ofShape, Finset.sum_const_zero]

end

end Sampling.Storage
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
