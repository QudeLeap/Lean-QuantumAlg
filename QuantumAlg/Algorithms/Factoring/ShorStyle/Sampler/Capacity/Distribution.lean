/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.FinPow
import all QuantumAlg.Util.PMF
import all QuantumAlg.Util.PMF.Uniform
import all QuantumAlg.Util.RSA.ResidueSampling
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

/-!
# The original proposal distribution from capacity-width uniform bits

Each capacity word splits into its high complement and its low active word.
The joint equivalence factors all original proposal positions at once.
Discarding the high complement leaves the entire original packed uniform
distribution, including the cases of zero active width and full capacity.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

noncomputable section

private lemma uniform_map_equiv {A B : Type} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (equiv : A ≃ B) :
    (finiteUniformPMF A).map equiv = finiteUniformPMF B := by
  ext value
  rw [← equiv.apply_symm_apply value, PMF.map_apply_of_injective _ _ equiv.injective]
  simp only [finiteUniformPMF_apply, Fintype.card_congr equiv]

private lemma uniform_map_snd (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (finiteUniformPMF (A × B)).map Prod.snd = finiteUniformPMF B := by
  classical
  ext value
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [finiteUniformPMF_apply, Fintype.card_prod, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  have sizeNonzero : (Fintype.card A : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have sizeFinite : (Fintype.card A : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl sizeNonzero) (Or.inl sizeFinite), ← mul_assoc,
    ENNReal.mul_inv_cancel sizeNonzero sizeFinite, one_mul]

/-- Split the exact capacity bits into all high words and one repacked original draw. -/
def split (extra active count : Nat) :
    Fin (2 ^ (count * (extra + active))) ≃
      (Fin count → Fin (2 ^ extra)) × Fin (2 ^ (count * active)) :=
  (RSA.fixedWidthWordsEquiv (extra + active) count).trans
    ((Equiv.piCongrRight fun _ => (prodEquiv (m := extra) (n := active)).symm).trans
      ((Equiv.arrowProdEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (RSA.fixedWidthWordsEquiv active count).symm)))

/-- The repacked draw's proposal is the low active word of the same original proposal. -/
lemma split_decoded (extra active count : Nat)
    (sample : Fin (2 ^ (count * (extra + active)))) (proposal : Fin count) :
    (RSA.decodeFixedWidthWords active count (split extra active count sample).2 proposal).val =
      (RSA.decodeFixedWidthWords (extra + active) count sample proposal).val % 2 ^ active := by
  change ((RSA.fixedWidthWordsEquiv active count)
    ((RSA.fixedWidthWordsEquiv active count).symm (fun index =>
      ((prodEquiv (m := extra) (n := active)).symm
        (RSA.fixedWidthWordsEquiv (extra + active) count sample index)).2)) proposal).val = _
  rw [Equiv.apply_symm_apply]
  exact prodEquiv_symm_snd_val _

/-- The joint low-word sample has the exact original uniform law. -/
lemma split_uniform (extra active count : Nat) :
    (finiteUniformPMF (Fin (2 ^ (count * (extra + active))))).map
        (fun sample => (split extra active count sample).2) =
      finiteUniformPMF (Fin (2 ^ (count * active))) := by
  let splitWords := split extra active count
  change (finiteUniformPMF _).map (Prod.snd ∘ splitWords) = _
  rw [← PMF.map_comp, uniform_map_equiv splitWords, uniform_map_snd]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
