/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.GroupWithZero.Nat

/-!
# Complete finite fibers of remainder sampling: uncompiled mathematical probe

No divisibility hypothesis is imposed. Every residue retains all source
labels, including the incomplete final block when the modulus does not divide
the capacity. No circuit, store, reference or execution law is asserted here.
-/

namespace QuantumAlg.ModuloSamplerProbe

/-- All source labels producing the requested remainder. -/
public abbrev Fiber (N M : Nat) (k : Fin M) :=
  {u : Fin N // u.val % M = k.val}

public lemma quotientRepresentative_lt (N M : Nat) (k : Fin M) (q : Fin (N / M)) :
    q.val * M + k.val < N := by
  have next : q.val + 1 ≤ N / M := q.isLt
  calc
    q.val * M + k.val < q.val * M + M := Nat.add_lt_add_left k.isLt _
    _ = (q.val + 1) * M := by rw [Nat.add_mul, one_mul]
    _ ≤ (N / M) * M := Nat.mul_le_mul_right M next
    _ ≤ N := Nat.div_mul_le_self N M

/-- One source label from each complete block; no exceptional source label is deleted. -/
public def quotientToFiber (N M : Nat) (k : Fin M) (q : Fin (N / M)) : Fiber N M k :=
  ⟨⟨q.val * M + k.val, quotientRepresentative_lt N M k q⟩, by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]⟩

public lemma quotientToFiber_injective (N M : Nat) (k : Fin M) :
    Function.Injective (quotientToFiber N M k) := by
  intro first second same
  apply Fin.ext
  have values : first.val * M + k.val = second.val * M + k.val :=
    congrArg (fun entry : Fiber N M k => entry.val.val) same
  have positive : 0 < M := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  exact mul_right_cancel₀ (Nat.ne_of_gt positive) (Nat.add_right_cancel values)

/-- Every remainder fiber contains at least one source label from each complete block. -/
public lemma quotient_le_fiber_card (N M : Nat) (k : Fin M) :
    N / M ≤ Fintype.card (Fiber N M k) := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (quotientToFiber N M k) (quotientToFiber_injective N M k)

public lemma one_le_quotient (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    1 ≤ N / M := Nat.div_pos fits positive

public lemma one_le_fiber_card (N M : Nat) (positive : 0 < M) (fits : M ≤ N) (k : Fin M) :
    1 ≤ Fintype.card (Fiber N M k) :=
  (one_le_quotient N M positive fits).trans (quotient_le_fiber_card N M k)

/-- Number of source labels belonging to complete modulus-sized blocks. -/
public def covered (N M : Nat) : Nat := (N / M) * M

public lemma modulus_le_covered (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    M ≤ covered N M := by
  have quotient := one_le_quotient N M positive fits
  simpa only [one_mul, covered] using Nat.mul_le_mul_right M quotient

public lemma covered_le_capacity (N M : Nat) : covered N M ≤ N :=
  Nat.div_mul_le_self N M

/-- At least half the complete source carrier is covered by full blocks. -/
public lemma capacity_le_twice_covered (N M : Nat) (positive : 0 < M) (fits : M ≤ N) :
    N ≤ 2 * covered N M := by
  have remainder := Nat.mod_lt N positive
  have reassemble : covered N M + N % M = N := Nat.div_add_mod' N M
  have block := modulus_le_covered N M positive fits
  omega

end QuantumAlg.ModuloSamplerProbe
