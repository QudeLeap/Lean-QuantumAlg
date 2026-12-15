/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
public import Mathlib.Data.ZMod.Basic

/-! # Secret witnesses for finite-cyclic discrete logarithms -/

namespace QuantumAlg.FiniteCyclicDLP.Canonical.Probability

universe u

variable {G : Type u} [Group G]

/-- The secret witness needed to identify the useful raw Fourier outcomes.
No classical recovery result is included in this input. -/
public structure SecretInput (P : KnownOrderProblem G) where
  /-- Advertised discrete logarithm modulo the known generator order. -/
  secret : ZMod P.order
  /-- The advertised scalar generates the problem target. -/
  target_eq_generator_pow : P.generator ^ secret.val = P.target

/-- The source-scoped target membership and known finite generator order
supply a bounded secret witness for the probability proof. This is a proof
parameter, not an executable input or an enumeration of group elements. -/
public noncomputable def SecretInput.ofKnownOrderProblem
    (P : KnownOrderProblem G) : SecretInput P := by
  classical
  have finiteGenerator : IsOfFinOrder P.generator :=
    orderOf_ne_zero_iff.mp (by
      rw [← P.order_eq_orderOf]
      exact P.order_ne_zero)
  have existsN : ∃ n : Nat, n ∈ Finset.range (orderOf P.generator) ∧
      P.generator ^ n = P.target := Finset.mem_image.mp
    (finiteGenerator.mem_zpowers_iff_mem_range_orderOf.mp P.target_mem_zpowers)
  let n := Classical.choose existsN
  have ⟨nRange, hpow⟩ := Classical.choose_spec existsN
  have bounded : n < P.order := by
    rw [P.order_eq_orderOf]
    exact Finset.mem_range.mp nRange
  let _ : NeZero P.order := ⟨P.order_ne_zero⟩
  exact ⟨(n : ZMod P.order), by
    simpa only [ZMod.val_natCast_of_lt bounded] using hpow⟩

end QuantumAlg.FiniteCyclicDLP.Canonical.Probability
