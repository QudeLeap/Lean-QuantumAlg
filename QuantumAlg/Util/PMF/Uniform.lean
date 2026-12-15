/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite uniform probability mass functions

Every element of a nonempty finite type has the reciprocal cardinality as its
probability. This construction stays in the discrete probability-mass carrier
used by execution semantics.
-/

namespace QuantumAlg

noncomputable section

/-- The normalized discrete uniform distribution on a nonempty finite type. -/
@[expose] public def finiteUniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top (Fintype.card α)))

/-- Each actual outcome has exactly one reciprocal-cardinality mass. -/
@[simp] public lemma finiteUniformPMF_apply (α : Type*) [Fintype α] [Nonempty α]
    (value : α) : finiteUniformPMF α value = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- A finite event has its cardinality fraction of the complete sample space. -/
public lemma finiteUniformPMF_finset (α : Type*) [Fintype α] [Nonempty α]
    (event : Finset α) :
    (finiteUniformPMF α).toOuterMeasure event =
      (event.card : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply_finset]
  simp only [finiteUniformPMF_apply, Finset.sum_const, nsmul_eq_mul]

end

end QuantumAlg
