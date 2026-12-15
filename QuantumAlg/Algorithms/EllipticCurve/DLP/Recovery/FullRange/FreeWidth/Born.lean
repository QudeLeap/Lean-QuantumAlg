/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.FreeWidth.Fourier
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.Probability
import all QuantumAlg.Util.EllipticCurve.FullRange.StrictWindow

/-!
# The strict-window mass inside a complete free-width Born experiment

The success event is a predicate on every physical frequency pair. Only the
mathematical event and fiber proof mention the secret; the evaluation map and
Fourier operator are separate parameters. No branch outside the subgroup range
is removed, and every Reference coordinate remains in the output injection.
-/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {order : Nat} [NeZero order]

/-- Every physical frequency, cyclic output, and Reference has its own output label. -/
def selectedOutput (width : Nat) (Output : Register)
    (cyclicLabel : ZMod order → Output.Index) (Reference : Register)
    (index : (Branch width × ZMod order) × Reference.Index) :
    (outputRegister width Output Reference).Index :=
  ((prodEquiv index.1.1, cyclicLabel index.1.2), index.2)

omit [NeZero order] in
lemma selectedOutput_injective (width : Nat) (Output : Register)
    (cyclicLabel : ZMod order → Output.Index) (injective : Function.Injective cyclicLabel)
    (Reference : Register) :
    Function.Injective (selectedOutput width Output cyclicLabel Reference) := by
  intro left right same
  apply Prod.ext
  · apply Prod.ext
    · exact prodEquiv.injective (congrArg (fun label => label.1.1) same)
    · exact injective (congrArg (fun label => label.1.2) same)
  · exact congrArg (fun label => label.2) same

private lemma normalizedReference_square_sum {Reference : Register}
    (reference : NormalizedVector Reference) :
    (∑ label : Reference.Index, ‖reference label‖ ^ 2) = 1 := by
  exact (EuclideanSpace.norm_sq_eq reference.vec).symm.trans
    (by rw [reference.norm_eq_one, one_pow])

/-- The complete cyclic kernel mass lower-bounds this certified ideal Born effect. -/
lemma branchEffect_recoverable_lower (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (secret : ZMod order)
    (cyclicLabel : ZMod order → Output.Index) (injective : Function.Injective cyclicLabel)
    (fiber : ∀ (branch : Branch width) (residue : ZMod order),
      evaluate branch = cyclicLabel residue ↔
        (branch.1.val : ZMod order) - secret * (branch.2.val : ZMod order) = residue)
    {Reference : Register} (reference : NormalizedVector Reference) :
    idealRecoverableMass width 0 secret ≤
      (branchEffect width Output evaluate (recoverableEvent width secret) Reference).weight
        (DensityOperator.ofPure (Geometry.sourceState width reference)) := by
  let value := fun output =>
    if readoutEvent width Output (recoverableEvent width secret) Reference output = true then
      ‖fourierState width Output evaluate reference output‖ ^ 2 else 0
  have nonnegative (output) : 0 ≤ value output := by
    dsimp only [value]
    split_ifs <;> positivity
  have selectedSum :
      (∑ index : (Branch width × ZMod order) × Reference.Index,
        value (selectedOutput width Output cyclicLabel Reference index)) =
      idealRecoverableMass width 0 secret := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold idealRecoverableMass
    apply Finset.sum_congr rfl
    intro raw _
    by_cases accepted : recoverableWindow width secret raw
    · simp only [ite_eq_left accepted]
      apply Finset.sum_congr rfl
      intro residue _
      have event := (recoverableEvent_iff width secret raw).mpr accepted
      change (∑ label : Reference.Index,
        if recoverableEvent width secret (prodEquiv.symm (prodEquiv raw)) = true then
          ‖fourierState width Output evaluate reference
            ((prodEquiv raw, cyclicLabel residue), label)‖ ^ 2 else 0) = _
      simp only [Equiv.symm_apply_apply, event, ite_true]
      calc
        _ = ∑ label : Reference.Index,
            ‖idealKernel width 0 secret raw.1 raw.2 residue * reference label‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro label _
          exact congrArg (fun amplitude : ℂ => ‖amplitude‖ ^ 2)
            (fourierState_selected_entry width Output evaluate secret cyclicLabel fiber
              reference raw residue label)
        _ = _ := by
          simp only [norm_mul, mul_pow, ← Finset.mul_sum, normalizedReference_square_sum,
            mul_one]
    · have event := (recoverableEvent_iff width secret raw).not.mpr accepted
      simp only [value, selectedOutput, readoutEvent, Equiv.symm_apply_apply,
        event, Bool.false_eq_true, ite_false, Finset.sum_const_zero, ite_eq_right accepted]
  have readoutLower : idealRecoverableMass width 0 secret ≤
      (readoutEffect width Output (recoverableEvent width secret) Reference).weight
        (DensityOperator.ofPure (fourierState width Output evaluate reference)) := by
    rw [readoutEffect_weight_pure]
    calc
      _ = ∑ index : (Branch width × ZMod order) × Reference.Index,
        value (selectedOutput width Output cyclicLabel Reference index) := selectedSum.symm
      _ = ∑ output ∈ Finset.univ.image (selectedOutput width Output cyclicLabel Reference),
          value output := by
        rw [Finset.sum_image
          (selectedOutput_injective width Output cyclicLabel injective Reference).injOn]
      _ ≤ ∑ output, value output :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun output _ _ => nonnegative output)
  exact readoutLower.trans_eq (branchEffect_fullSource_weight width Output evaluate
    (recoverableEvent width secret) reference).symm

/-- Oversampling is the only width/order inequality needed by the ideal numerical floor. -/
lemma branchEffect_recoverable_floor (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (secret : ZMod order)
    (cyclicLabel : ZMod order → Output.Index) (injective : Function.Injective cyclicLabel)
    (fiber : ∀ (branch : Branch width) (residue : ZMod order),
      evaluate branch = cyclicLabel residue ↔
        (branch.1.val : ZMod order) - secret * (branch.2.val : ZMod order) = residue)
    (oversampling : 16 * order ≤ 2 ^ width)
    {Reference : Register} (reference : NormalizedVector Reference) :
    (55 : ℝ) / 64 - 1 / order ≤
      (branchEffect width Output evaluate (recoverableEvent width secret) Reference).weight
        (DensityOperator.ofPure (Geometry.sourceState width reference)) :=
  (idealRecoverableMass_ge width (0 : ZMod order) secret oversampling).trans
    (branchEffect_recoverable_lower width Output evaluate secret cyclicLabel injective fiber
      reference)

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
