/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.FreeWidth.Born

/-!
# Coherent full-range floors at a free physical width

The supplied width is unrelated to the minimal bit length of the order.
The existing coherent-good-vector comparison and cyclic tail analysis are
reused without reproducing their proofs. Connecting an actual program to
the ideal evaluation and proving its good-weight agreement are separate tasks.
-/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

variable {G : Type*} [Group G] {order : Nat} [NeZero order]

/-- A scalar capacity supplies the required oversampling even when it has slack. -/
lemma oversampling_of_capacity (scalarCapacity order : Nat)
    (capacity : order ≤ 2 ^ scalarCapacity) :
    16 * order ≤ 2 ^ (scalarCapacity + 4) := by
  calc
    _ ≤ 16 * 2 ^ scalarCapacity := Nat.mul_le_mul_left 16 capacity
    _ = _ := by rw [Nat.pow_add]; norm_num; omega

/-- Equality on the complete coherent good density transfers the free-width ideal floor. -/
lemma effect_lower_of_good_weight (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (secret : ZMod order)
    (cyclicLabel : ZMod order → Output.Index) (injective : Function.Injective cyclicLabel)
    (fiber : ∀ (branch : Branch width) (residue : ZMod order),
      evaluate branch = cyclicLabel residue ↔
        (branch.1.val : ZMod order) - secret * (branch.2.val : ZMod order) = residue)
    (oversampling : 16 * order ≤ 2 ^ width)
    (steps : Nat) (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) (seed : G)
    {Reference : Register} (reference : NormalizedVector Reference)
    (actual : Effect ((Geometry.branchRegister width).prod Reference))
    (agrees : actual.weight (DensityOperator.ofSubnormalizedVector
        (Geometry.goodVector width steps selected addend seed reference)
        (Geometry.goodVector_norm_le_one width steps selected addend seed reference)) =
      (branchEffect width Output evaluate (recoverableEvent width secret) Reference).weight
        (DensityOperator.ofSubnormalizedVector
          (Geometry.goodVector width steps selected addend seed reference)
          (Geometry.goodVector_norm_le_one width steps selected addend seed reference))) :
    (55 : ℝ) / 64 - 1 / order -
        4 * Real.sqrt (exceptionalMass width steps selected addend seed) ≤
      actual.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) := by
  let ideal := branchEffect width Output evaluate (recoverableEvent width secret) Reference
  have comparison := Geometry.effect_weight_le_add_four_sqrt width steps selected addend seed
    reference actual ideal agrees
  have lower := branchEffect_recoverable_floor width Output evaluate secret cyclicLabel
    injective fiber oversampling reference
  exact sub_le_iff_le_add.mpr (lower.trans comparison)

/-- Entrywise good-pair agreement retains all off-diagonal Reference cross terms. -/
lemma effect_lower_of_good_matrix (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (secret : ZMod order)
    (cyclicLabel : ZMod order → Output.Index) (injective : Function.Injective cyclicLabel)
    (fiber : ∀ (branch : Branch width) (residue : ZMod order),
      evaluate branch = cyclicLabel residue ↔
        (branch.1.val : ZMod order) - secret * (branch.2.val : ZMod order) = residue)
    (oversampling : 16 * order ≤ 2 ^ width)
    (steps : Nat) (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) (seed : G)
    {Reference : Register} (reference : NormalizedVector Reference)
    (actual : Effect ((Geometry.branchRegister width).prod Reference))
    (agrees : ∀ left right : ((Geometry.branchRegister width).prod Reference).Index,
      left.1 ∈ admissibleBranches width steps selected addend seed →
      right.1 ∈ admissibleBranches width steps selected addend seed →
      actual.matrix left right =
        (branchEffect width Output evaluate (recoverableEvent width secret) Reference).matrix
          left right) :
    (55 : ℝ) / 64 - 1 / order -
        4 * Real.sqrt (exceptionalMass width steps selected addend seed) ≤
      actual.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) := by
  let ideal := branchEffect width Output evaluate (recoverableEvent width secret) Reference
  have good := Geometry.goodVector_weight_eq_of_matrix width steps selected addend seed
    reference actual ideal agrees
  exact effect_lower_of_good_weight width Output evaluate secret cyclicLabel injective fiber
    oversampling steps selected addend seed reference actual good

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
