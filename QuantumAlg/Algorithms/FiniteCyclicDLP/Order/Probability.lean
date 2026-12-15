/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.BornBridge.Probability
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Probability
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Probability.Fiber
public import QuantumAlg.Algorithms.FiniteCyclicDLP.Probability.Selected
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.BornBridge.State
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Probability
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Probability.Fiber
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Probability.Selected

/-!
# Born success floor for the native-dimensional finite-cyclic DLP experiment

Selected hidden-line amplitudes are reconstructed at actual finite-group basis
labels of the native circuit.  Their lower bound is summed in the terminal
Born distribution of that same circuit.
-/

namespace QuantumAlg

open scoped BigOperators

noncomputable section

namespace FiniteCyclicDLP
namespace OrderProbability

universe u

variable {G : Type u} [Group G] [Fintype G]
variable {P : KnownOrderProblem G}

/-- Native group-basis state for one generator-power fibre. -/
def selectedTail (P : KnownOrderProblem G) (k : Fin P.order) : G :=
  P.generator ^ k.val

omit [Fintype G] in
/-- Distinct generator powers in the declared order occupy distinct clean-tail
basis states. -/
lemma selectedTail_injective (P : KnownOrderProblem G) :
    Function.Injective (selectedTail P) := by
  intro left right h
  have hmod := (pow_inj_mod).mp h
  apply Fin.ext
  simpa [P.order_eq_orderOf.symm, Nat.mod_eq_of_lt left.isLt,
    Nat.mod_eq_of_lt right.isLt] using hmod

/-- On one selected group fiber, the native post-oracle state has one
contributing left exponent for each source-range right exponent. -/
lemma postOracleVec_apply_selectedTail
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (left : Fin (2 ^ orderWidth P)) (right k : Fin P.order) :
    OrderBornBridge.postOracleVec P expansion
        (OrderBornBridge.fullBasis P left
          ⟨right.val, right.isLt.trans_le (order_le_fourierModulus P)⟩
          (selectedTail P k)) =
      if left.val =
          (FiniteCyclicDLP.Probability.fiberLeft P input k right).val then
        OrderPreparation.invSqrtOrder P.order * OrderPreparation.invSqrtOrder P.order
      else 0 := by
  classical
  rw [OrderBornBridge.postOracleVec_support]
  simp only [right.isLt, ite_true]
  by_cases hleft : left.val < P.order
  · simp only [hleft, ite_true]
    have htail :
        selectedTail P k =
            P.toSourceScope.oracleMultiplier left.val right.val ↔
          left.val =
            (FiniteCyclicDLP.Probability.fiberLeft P input k right).val := by
      constructor
      · intro h
        have hiff :=
          (FiniteCyclicDLP.Probability.oracleMultiplier_eq_generator_pow_iff
            P input ⟨left.val, hleft⟩ right k).mp h.symm
        exact congrArg Fin.val hiff
      · intro h
        have hfin :
            (⟨left.val, hleft⟩ : Fin P.order) =
              FiniteCyclicDLP.Probability.fiberLeft P input k right :=
          Fin.ext h
        have hgroup :
            P.toSourceScope.oracleMultiplier left.val right.val =
              P.generator ^ k.val := by
          rw [congrArg Fin.val hfin]
          exact FiniteCyclicDLP.Probability.oracleMultiplier_fiber P input k right
        simpa [selectedTail] using hgroup.symm
    rw [if_congr htail rfl rfl]
  · have hne :
        left.val ≠
          (FiniteCyclicDLP.Probability.fiberLeft P input k right).val := by
      intro h
      exact hleft
        (h ▸ (FiniteCyclicDLP.Probability.fiberLeft P input k right).isLt)
    simp [hleft, hne]

/-- Zero-extended selected-tail formula for an arbitrary raw right label. -/
lemma postOracleVec_apply_selectedTail_raw
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (left right : Fin (2 ^ orderWidth P)) (k : Fin P.order) :
    OrderBornBridge.postOracleVec P expansion
        (OrderBornBridge.fullBasis P left right (selectedTail P k)) =
      if hright : right.val < P.order then
        if left.val =
            (FiniteCyclicDLP.Probability.fiberLeft P input k
              ⟨right.val, hright⟩).val then
          OrderPreparation.invSqrtOrder P.order * OrderPreparation.invSqrtOrder P.order
        else 0
      else 0 := by
  by_cases hright : right.val < P.order
  · have h := postOracleVec_apply_selectedTail input expansion left
      (⟨right.val, hright⟩ : Fin P.order) k
    have hlift :
        (⟨(⟨right.val, hright⟩ : Fin P.order).val,
          (⟨right.val, hright⟩ : Fin P.order).isLt.trans_le
            (order_le_fourierModulus P)⟩ :
          Fin (2 ^ orderWidth P)) = right :=
      Fin.ext rfl
    rw [hlift] at h
    simpa [hright] using h
  · rw [OrderBornBridge.postOracleVec_support]
    simp [hright]

/-- At a selected group tail, the native-circuit amplitude is the same exact
hidden-line sum used by the finite-cyclic DLP analysis. -/
lemma circuitAmplitude_selectedTail_eq_sum
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (left right : Fin (2 ^ orderWidth P)) (k : Fin P.order) :
    OrderBornBridge.circuitAmplitude P expansion left right (selectedTail P k) =
      ∑ sourceRight : Fin P.order,
        FiniteCyclicDLP.Probability.selectedFiberTerm
          input left right k sourceRight := by
  classical
  unfold OrderBornBridge.circuitAmplitude
  rw [Finset.sum_comm]
  calc
    (∑ sourceRight : Fin (2 ^ orderWidth P),
        ∑ sourceLeft : Fin (2 ^ orderWidth P),
          star (invSqrtN (orderWidth P) *
              ω (orderWidth P) ^ (sourceLeft.val * left.val)) *
            star (invSqrtN (orderWidth P) *
              ω (orderWidth P) ^ (sourceRight.val * right.val)) *
            OrderBornBridge.postOracleVec P expansion
              (OrderBornBridge.fullBasis P sourceLeft sourceRight
                (selectedTail P k))) =
      ∑ sourceRight : Fin (2 ^ orderWidth P),
        if hright : sourceRight.val < P.order then
          FiniteCyclicDLP.Probability.selectedFiberTerm input left right k
            ⟨sourceRight.val, hright⟩
        else 0 := by
      apply Finset.sum_congr rfl
      intro sourceRight _
      simp_rw [postOracleVec_apply_selectedTail_raw input expansion]
      by_cases hright : sourceRight.val < P.order
      · simp only [hright, dite_true]
        simp_rw [mul_ite, mul_zero]
        let selected : Fin (2 ^ orderWidth P) :=
          ⟨(FiniteCyclicDLP.Probability.fiberLeft P input k
              ⟨sourceRight.val, hright⟩).val,
            (FiniteCyclicDLP.Probability.fiberLeft P input k
              ⟨sourceRight.val, hright⟩).isLt.trans_le
                (order_le_fourierModulus P)⟩
        rw [Fintype.sum_eq_single selected]
        · simp [selected, FiniteCyclicDLP.Probability.selectedFiberTerm,
            Canonical.Probability.selectedFiberTerm,
            OrderPreparation.invSqrtOrder, FiniteCyclicDLP.invSqrtOrder]
        · intro other hne
          have hval :
              other.val ≠
                (FiniteCyclicDLP.Probability.fiberLeft P input k
                  ⟨sourceRight.val, hright⟩).val := by
            intro h
            exact hne (Fin.ext h)
          simp [hval]
      · simp [hright]
    _ = ∑ sourceRight : Fin P.order,
        FiniteCyclicDLP.Probability.selectedFiberTerm
          input left right k sourceRight :=
      FiniteCyclicDLP.Probability.sum_fin_fourierModulus_if_sourceRange P
        (FiniteCyclicDLP.Probability.selectedFiberTerm input left right k)

private lemma selected_amplitude_norm_of_fibre_bound
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (unit : (ZMod P.order)ˣ) (tail : Fin P.order)
    (coefficient : ℝ)
    (fibreBound : (P.order : ℝ) * coefficient ≤
      ‖∑ b : Fin P.order, FiniteCyclicDLP.Probability.selectedFiberPhase P input unit tail b‖) :
    coefficient / (fourierModulus P : ℝ) ≤
      ‖OrderBornBridge.circuitAmplitude P expansion
        (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
        (FiniteCyclicDLP.Probability.selectedIndex P
          (-input.secret * (unit : ZMod P.order)))
        (selectedTail P tail)‖ := by
  rw [circuitAmplitude_selectedTail_eq_sum]
  rw [show
    (∑ sourceRight : Fin P.order,
      FiniteCyclicDLP.Probability.selectedFiberTerm input
        (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
        (FiniteCyclicDLP.Probability.selectedIndex P
          (-input.secret * (unit : ZMod P.order)))
        tail sourceRight) =
      ∑ sourceRight : Fin P.order,
        FiniteCyclicDLP.Probability.amplitudeScale P *
          FiniteCyclicDLP.Probability.selectedFiberPhase P input unit tail
            sourceRight by
    apply Finset.sum_congr rfl
    intro sourceRight _
    exact FiniteCyclicDLP.Probability.selectedFiberTerm_eq_scale_mul_phase
      P input unit tail sourceRight]
  rw [← Finset.mul_sum, norm_mul]
  have hmodulus : (0 : ℝ) < fourierModulus P := by
    unfold fourierModulus
    positivity
  have hscale :
      ‖FiniteCyclicDLP.Probability.amplitudeScale P‖ =
        (((fourierModulus P : ℝ) * (P.order : ℝ))⁻¹) := by
    have hpow :
        ‖(((2 : ℝ) ^ orderWidth P : ℂ))‖ =
          (2 : ℝ) ^ orderWidth P := by
      rw [norm_pow]
      norm_num
    have horderNorm : ‖((P.order : ℝ) : ℂ)‖ = (P.order : ℝ) := by
      norm_num
    unfold FiniteCyclicDLP.Probability.amplitudeScale
    unfold Canonical.Probability.amplitudeScale
    rw [norm_mul, norm_inv, norm_inv, hpow, horderNorm, ← mul_inv]
    congr 2
    norm_num [fourierModulus, Nat.cast_pow]
  rw [hscale]
  calc
    coefficient / (fourierModulus P : ℝ) =
        (((fourierModulus P : ℝ) * (P.order : ℝ))⁻¹) *
          ((P.order : ℝ) * coefficient) := by
      have horder : (0 : ℝ) < P.order := by exact_mod_cast P.order_pos
      have hmodulus : (0 : ℝ) < fourierModulus P := by unfold fourierModulus; positivity
      field_simp
    _ ≤ (((fourierModulus P : ℝ) * (P.order : ℝ))⁻¹) *
        ‖∑ sourceRight : Fin P.order,
          FiniteCyclicDLP.Probability.selectedFiberPhase P input unit tail
            sourceRight‖ := by
      exact mul_le_mul_of_nonneg_left fibreBound (by positivity)

/-- The selected native amplitude has norm at least `1/(2q)`. -/
lemma one_div_two_fourierModulus_le_norm_circuitAmplitude_selected
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (unit : (ZMod P.order)ˣ) (tail : Fin P.order) :
    1 / (2 * (fourierModulus P : ℝ)) ≤
      ‖OrderBornBridge.circuitAmplitude P expansion
        (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
        (FiniteCyclicDLP.Probability.selectedIndex P
          (-input.secret * (unit : ZMod P.order)))
        (selectedTail P tail)‖ := by
  have bound := FiniteCyclicDLP.Probability.half_order_le_norm_sum_selectedFiberPhase
    P input unit tail
  have scaled := selected_amplitude_norm_of_fibre_bound input expansion unit tail
    (1 / 2) (by simpa only [div_eq_mul_inv, one_mul] using bound)
  simpa only [div_div] using scaled

private lemma selected_pointwise_le_born_of_tail
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (unit : (ZMod P.order)ˣ) (floor : ENNReal)
    (htail : ∀ tail : Fin P.order,
      floor ≤ ENNReal.ofReal
        (‖OrderBornBridge.circuitAmplitude P expansion
          (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
          (FiniteCyclicDLP.Probability.selectedIndex P
            (-input.secret * (unit : ZMod P.order)))
          (selectedTail P tail)‖ ^ 2)) :
    P.order • floor ≤
      (OrderBornBridge.outcomePMF P expansion)
        (FiniteCyclicDLP.Probability.selectedOutcome P input unit) := by
  classical
  have selectedEq :
      FiniteCyclicDLP.Probability.selectedOutcome P input unit =
        OrderBornBridge.measurementOutcome P
          (prodEquiv
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order),
              FiniteCyclicDLP.Probability.selectedIndex P
                (-input.secret * (unit : ZMod P.order)))) := by
    unfold FiniteCyclicDLP.Probability.selectedOutcome
      Canonical.Probability.selectedRawOutcome
    exact (OrderBornBridge.measurementOutcome_eq_source P _).symm
  rw [selectedEq]
  change
    P.order • floor ≤
      (OrderBornBridge.outcomePMF P expansion)
        (OrderBornBridge.measurementOutcome P
          (prodEquiv
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order),
              FiniteCyclicDLP.Probability.selectedIndex P
                (-input.secret * (unit : ZMod P.order)))))
  rw [OrderBornBridge.bornOutcomeProbability_eq_groupMarginal]
  calc
    -- [E23, arxiv-v5.tex:233-255] sums the probability over every tail.
    P.order • floor =
        ∑ tail : Fin P.order,
          floor := by simp
    _ ≤ ∑ tail : Fin P.order,
        ENNReal.ofReal
          (‖OrderBornBridge.circuitAmplitude P expansion
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
            (FiniteCyclicDLP.Probability.selectedIndex P
              (-input.secret * (unit : ZMod P.order)))
            (selectedTail P tail)‖ ^ 2) :=
      Finset.sum_le_sum fun tail _ => htail tail
    _ = (Finset.univ.image (selectedTail P)).sum
        (fun tail =>
          ENNReal.ofReal
            (‖OrderBornBridge.circuitAmplitude P expansion
              (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
              (FiniteCyclicDLP.Probability.selectedIndex P
                (-input.secret * (unit : ZMod P.order))) tail‖ ^ 2)) := by
      rw [Finset.sum_image (selectedTail_injective P).injOn]
    _ ≤ ∑ tail : G,
        ENNReal.ofReal
          (‖OrderBornBridge.circuitAmplitude P expansion
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
            (FiniteCyclicDLP.Probability.selectedIndex P
              (-input.secret * (unit : ZMod P.order))) tail‖ ^ 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (by intro tail _; simp) ?_
      intro tail _ _
      exact bot_le

/-- Every selected recoverable outcome has the existing pointwise floor in
the actual native terminal Born distribution. -/
lemma selectedOutcomePointwiseLowerBound_le_bornProbability
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    (unit : (ZMod P.order)ˣ) :
    FiniteCyclicDLP.Probability.selectedOutcomePointwiseLowerBound P ≤
      (OrderBornBridge.outcomePMF P expansion)
        (FiniteCyclicDLP.Probability.selectedOutcome P input unit) := by
  classical
  have htail (tail : Fin P.order) :
      FiniteCyclicDLP.Probability.selectedTailPointwiseLowerBound P ≤
        ENNReal.ofReal
          (‖OrderBornBridge.circuitAmplitude P expansion
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
            (FiniteCyclicDLP.Probability.selectedIndex P
              (-input.secret * (unit : ZMod P.order)))
            (selectedTail P tail)‖ ^ 2) := by
    have hamp :=
      one_div_two_fourierModulus_le_norm_circuitAmplitude_selected
        input expansion unit tail
    have hsquare :
        1 / (4 * (fourierModulus P : ℝ) ^ 2) ≤
          ‖OrderBornBridge.circuitAmplitude P expansion
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
            (FiniteCyclicDLP.Probability.selectedIndex P
              (-input.secret * (unit : ZMod P.order)))
            (selectedTail P tail)‖ ^ 2 := by
      calc
        1 / (4 * (fourierModulus P : ℝ) ^ 2) =
            (1 / (2 * (fourierModulus P : ℝ))) ^ 2 := by
          field_simp
          ring
        _ ≤ ‖OrderBornBridge.circuitAmplitude P expansion
            (FiniteCyclicDLP.Probability.selectedIndex P (unit : ZMod P.order))
            (FiniteCyclicDLP.Probability.selectedIndex P
              (-input.secret * (unit : ZMod P.order)))
            (selectedTail P tail)‖ ^ 2 :=
          (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hamp
    unfold FiniteCyclicDLP.Probability.selectedTailPointwiseLowerBound
      Canonical.Probability.selectedTailPointwiseLowerBound
    exact ENNReal.ofReal_le_ofReal hsquare
  exact selected_pointwise_le_born_of_tail input expansion unit _ htail


private lemma selected_family_le_born_of_pointwise
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order)
    [NeZero P.order] (floor : ENNReal)
    (pointwise : ∀ unit : (ZMod P.order)ˣ,
      floor ≤ (OrderBornBridge.outcomePMF P expansion)
        (FiniteCyclicDLP.Probability.selectedOutcome P input unit)) :
    Fintype.card (ZMod P.order)ˣ • floor ≤
      (OrderBornBridge.outcomePMF P expansion).toOuterMeasure
        {outcome |
          outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input} := by
  classical
  let distribution := (OrderBornBridge.outcomePMF P expansion)
  calc
    Fintype.card (ZMod P.order)ˣ • floor =
        ∑ _unit : (ZMod P.order)ˣ, floor := by simp
    _ ≤ ∑ unit : (ZMod P.order)ˣ,
        distribution (FiniteCyclicDLP.Probability.selectedOutcome P input unit) := by
      exact Finset.sum_le_sum fun unit _ => pointwise unit
    _ = (FiniteCyclicDLP.Probability.selectedOutcomeFamily P input).sum
        distribution := by
      change (∑ unit : (ZMod P.order)ˣ,
          distribution
            (Canonical.Probability.selectedRawOutcome P input unit)) =
        (Finset.univ.image
          (Canonical.Probability.selectedRawOutcome P input)).sum distribution
      rw [← Finset.sum_image
        (FiniteCyclicDLP.Probability.selectedOutcome_injective P input).injOn]
    _ = (FiniteCyclicDLP.Probability.selectedOutcomeFamily P input).sum
        (Set.indicator
          {outcome |
            outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input}
          distribution) := by
      apply Finset.sum_congr rfl
      intro outcome houtcome
      simp [houtcome]
    _ ≤ Finset.univ.sum
        (Set.indicator
          {outcome |
            outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input}
          distribution) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (by intro outcome _; simp) ?_
      intro outcome _ _
      by_cases hselected :
          outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input <;>
        simp [hselected]
    _ = (OrderBornBridge.outcomePMF P expansion).toOuterMeasure
        {outcome |
          outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input} := by
      change Finset.univ.sum
          (Set.indicator
            {outcome |
              outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input}
            distribution) =
        distribution.toOuterMeasure
          {outcome |
            outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input}
      symm
      exact PMF.toOuterMeasure_apply_fintype distribution _

/-- The summed selected-family floor lies below the mass of the exact finite family. -/
public lemma selectedOutcomeFamilyLowerBound_le_bornSelectedProbability
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order) :
    FiniteCyclicDLP.Probability.selectedOutcomeFamilyLowerBound P ≤
      (OrderBornBridge.outcomePMF P expansion).toOuterMeasure
        {outcome | outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input} := by
  let _ : NeZero P.order := ⟨P.order_ne_zero⟩
  exact selected_family_le_born_of_pointwise input expansion _
    (selectedOutcomePointwiseLowerBound_le_bornProbability input expansion)

/-- The centered phase bound triples the old floor on the same selected family. -/
public lemma three_smul_selectedOutcomeFamilyLowerBound_le_bornSelectedProbability
    (input : FiniteCyclicDLP.Input P) (expansion : OrderExpansion P.order) :
    3 • FiniteCyclicDLP.Probability.selectedOutcomeFamilyLowerBound P ≤
      (OrderBornBridge.outcomePMF P expansion).toOuterMeasure
        {outcome | outcome ∈ FiniteCyclicDLP.Probability.selectedOutcomeFamily P input} := by
  let _ : NeZero P.order := ⟨P.order_ne_zero⟩
  let floor := FiniteCyclicDLP.Probability.selectedTailPointwiseLowerBound P
  have pointwise (unit : (ZMod P.order)ˣ) :
      P.order • (3 • floor) ≤ (OrderBornBridge.outcomePMF P expansion)
        (FiniteCyclicDLP.Probability.selectedOutcome P input unit) := by
    apply selected_pointwise_le_born_of_tail input expansion unit
    intro tail
    have bound := Canonical.Probability.centered_order_le_norm_sum_selectedFiberPhase
      P input unit tail
    have amplitude := selected_amplitude_norm_of_fibre_bound input expansion unit tail
      (Real.sqrt 3 / 2) bound
    have coefficient_nonneg : 0 ≤ (Real.sqrt 3 / 2) / (fourierModulus P : ℝ) := by
      positivity
    have square := (sq_le_sq₀ coefficient_nonneg (norm_nonneg _)).2 amplitude
    have square_coefficient :
        ((Real.sqrt 3 / 2) / (fourierModulus P : ℝ)) ^ 2 =
          3 * (1 / (4 * (fourierModulus P : ℝ) ^ 2)) := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [square_coefficient] at square
    change 3 • ENNReal.ofReal (1 / (4 * (fourierModulus P : ℝ) ^ 2)) ≤ _
    rw [← ENNReal.ofReal_nsmul]
    apply ENNReal.ofReal_le_ofReal
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using square
  have lower := selected_family_le_born_of_pointwise input expansion _ pointwise
  simpa only [floor, FiniteCyclicDLP.Probability.selectedOutcomeFamilyLowerBound,
    Canonical.Probability.selectedRawOutcomeFamilyLowerBound,
    Canonical.Probability.selectedRawOutcomePointwiseLowerBound, nsmul_eq_mul,
    mul_left_comm, mul_assoc, mul_comm] using lower


end OrderProbability
end FiniteCyclicDLP

end

end QuantumAlg
