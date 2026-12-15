/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.EllipticCurve
import all QuantumAlg.Util.FiniteCyclicDLP
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Logic.Equiv.Fintype

/-! # Nonidentity offsets in a known-order elliptic-curve subgroup -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Measured

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Exactly the nonidentity elements of the original cyclic subgroup are candidate offsets. -/
def candidateOffsets (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) :
    Finset (GroupPoint E) := by
  classical
  have generatorFiniteOrder : IsOfFinOrder problem.generator := by
    rw [← orderOf_pos_iff, ← problem.order_eq_orderOf]
    exact problem.order_pos
  have subgroupFinite : (Subgroup.zpowers problem.generator : Set (GroupPoint E)).Finite :=
    generatorFiniteOrder.finite_zpowers
  let _ : Fintype (Subgroup.zpowers problem.generator) := subgroupFinite.fintype
  exact (Subgroup.zpowers problem.generator : Set (GroupPoint E)).toFinset.erase 1

/-- Candidate membership records the original subgroup and the explicit nonidentity condition. -/
lemma mem_candidateOffsets (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E))
    (offset : GroupPoint E) :
    offset ∈ candidateOffsets problem ↔
      offset ∈ Subgroup.zpowers problem.generator ∧ offset ≠ 1 := by
  classical
  unfold candidateOffsets
  simp only [Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe]
  tauto

/-- Removing the identity leaves exactly the original order minus one candidates. -/
lemma candidateOffsets_card (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E)) :
    (candidateOffsets problem).card = problem.order - 1 := by
  classical
  have generatorFiniteOrder : IsOfFinOrder problem.generator := by
    rw [← orderOf_pos_iff, ← problem.order_eq_orderOf]
    exact problem.order_pos
  have subgroupFinite : (Subgroup.zpowers problem.generator : Set (GroupPoint E)).Finite :=
    generatorFiniteOrder.finite_zpowers
  let _ : Fintype (Subgroup.zpowers problem.generator) := subgroupFinite.fintype
  have identityMember : (1 : GroupPoint E) ∈
      (Subgroup.zpowers problem.generator : Set (GroupPoint E)).toFinset := by
    simpa only [Set.mem_toFinset, SetLike.mem_coe] using
      (Subgroup.zpowers problem.generator).one_mem
  unfold candidateOffsets
  rw [Finset.card_erase_of_mem identityMember, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  change Nat.card (Subgroup.zpowers problem.generator) - 1 = problem.order - 1
  rw [Nat.card_zpowers, ← problem.order_eq_orderOf]

/-- Every original problem of order at least two supplies a nonidentity offset candidate. -/
lemma candidateOffsets_nonempty
    (problem : FiniteCyclicDLP.KnownOrderProblem (GroupPoint E))
    (orderAtLeastTwo : 2 ≤ problem.order) : (candidateOffsets problem).Nonempty := by
  rw [← Finset.card_pos, candidateOffsets_card]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Measured
