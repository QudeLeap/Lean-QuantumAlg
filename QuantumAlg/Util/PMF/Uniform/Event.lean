/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform

/-!
# Events under finite uniform probability mass functions

The event probability is derived from the normalized discrete distribution's
actual point masses, including events represented by a finite subtype.
-/

namespace QuantumAlg

noncomputable section

/-- Every element of the finite sample carrier has positive uniform support. -/
@[simp] public lemma finiteUniformPMF_support (α : Type*) [Fintype α] [Nonempty α] :
    (finiteUniformPMF α).support = Set.univ := by
  ext value
  simp only [PMF.mem_support_iff, finiteUniformPMF_apply, Set.mem_univ, iff_true]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card α))

/-- A finite set event has the ratio of event cardinality to sample cardinality. -/
public lemma finiteUniformPMF_set (α : Type*) [Fintype α] [Nonempty α]
    (event : Set α) [Fintype event] :
    (finiteUniformPMF α).toOuterMeasure event =
      (Fintype.card event : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  calc
    (finiteUniformPMF α).toOuterMeasure event =
        (finiteUniformPMF α).toOuterMeasure (event.toFinset : Set α) := by simp
    _ = (event.toFinset.card : ENNReal) * (Fintype.card α : ENNReal)⁻¹ :=
      finiteUniformPMF_finset α event.toFinset
    _ = (Fintype.card event : ENNReal) / (Fintype.card α : ENNReal) := by
      rw [Set.toFinset_card, div_eq_mul_inv]

end

end QuantumAlg
