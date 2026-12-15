/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput

/-! # Complete exponent branches evaluated in a finite group output basis -/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open FiniteCyclicDLP FiniteCyclicDLP.Canonical.Probability

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

variable {G : Type} [Group G]

private lemma oracleMultiplier_residue (problem : KnownOrderProblem G)
    (input : SecretInput problem) (left right : Nat) (residue : ZMod problem.order) :
    problem.toSourceScope.oracleMultiplier left right = problem.generator ^ residue.val ↔
      (left : ZMod problem.order) - input.secret * (right : ZMod problem.order) = residue := by
  let : NeZero problem.order := ⟨problem.order_ne_zero⟩
  rw [SourceScope.oracleMultiplier, ← input.target_eq_generator_pow, ← pow_mul,
    mul_inv_eq_iff_eq_mul, ← pow_add, pow_inj_mod, ← problem.order_eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  exact sub_eq_iff_eq_add.symm

/-- The exact seeded group value for every physical source pair. -/
def groupOutput (width : Nat) (problem : KnownOrderProblem G) (seed : G)
    (branch : Branch width) : G :=
  seed * problem.toSourceScope.oracleMultiplier branch.1.val branch.2.val

/-- All evaluation outputs, with no subgroup-range truncation of the source. -/
def groupLabels (width : Nat) (problem : KnownOrderProblem G) (seed : G) : Finset G :=
  Finset.univ.image (groupOutput width problem seed)

/-- Exact group values form a finite mathematical output basis. -/
def groupRegister (width : Nat) (problem : KnownOrderProblem G) (seed : G) : Register where
  Index := {value // value ∈ groupLabels width problem seed}
  fintype := inferInstance
  decEq := inferInstance

def groupLabel (width : Nat) (problem : KnownOrderProblem G) (seed : G)
    (branch : Branch width) : (groupRegister width problem seed).Index :=
  ⟨groupOutput width problem seed branch,
    Finset.mem_image.mpr ⟨branch, Finset.mem_univ _, rfl⟩⟩

/-- Capacity embeds a residue via its own source branch, without changing physical width. -/
def residueSource (width : Nat) (problem : KnownOrderProblem G)
    (capacity : problem.order ≤ 2 ^ width) (residue : Fin problem.order) : Fin (2 ^ width) :=
  ⟨residue.val, residue.isLt.trans_le capacity⟩

def selectedGroupLabel (width : Nat) (problem : KnownOrderProblem G) (seed : G)
    (capacity : problem.order ≤ 2 ^ width) (residue : Fin problem.order) :
    (groupRegister width problem seed).Index :=
  groupLabel width problem seed (residueSource width problem capacity residue, 0)

lemma selectedGroupLabel_value (width : Nat) (problem : KnownOrderProblem G) (seed : G)
    (capacity : problem.order ≤ 2 ^ width) (residue : Fin problem.order) :
    (selectedGroupLabel width problem seed capacity residue).val =
      seed * problem.generator ^ residue.val := by
  simp [selectedGroupLabel, groupLabel, groupOutput, residueSource, SourceScope.oracleMultiplier]

lemma selectedGroupLabel_injective (width : Nat) (problem : KnownOrderProblem G) (seed : G)
    (capacity : problem.order ≤ 2 ^ width) :
    Function.Injective (selectedGroupLabel width problem seed capacity) := by
  intro left right same
  have values := congrArg (fun label => label.val) same
  rw [selectedGroupLabel_value, selectedGroupLabel_value] at values
  have powers := (pow_inj_mod).mp (mul_left_cancel values)
  apply Fin.ext
  simpa [problem.order_eq_orderOf.symm, Nat.mod_eq_of_lt left.isLt,
    Nat.mod_eq_of_lt right.isLt] using powers

/-- All cyclic residues name exact output basis labels, retaining their actual group values. -/
def cyclicGroupLabel (width : Nat) (problem : KnownOrderProblem G) [NeZero problem.order]
    (seed : G) (capacity : problem.order ≤ 2 ^ width) (residue : ZMod problem.order) :
    (groupRegister width problem seed).Index :=
  selectedGroupLabel width problem seed capacity ⟨residue.val, ZMod.val_lt residue⟩

lemma cyclicGroupLabel_injective (width : Nat) (problem : KnownOrderProblem G)
    [NeZero problem.order] (seed : G) (capacity : problem.order ≤ 2 ^ width) :
    Function.Injective (cyclicGroupLabel width problem seed capacity) := by
  intro left right same
  have values := congrArg Fin.val
    (selectedGroupLabel_injective width problem seed capacity same)
  exact ZMod.val_injective problem.order values

/-- Seed cancellation identifies every physical branch with the same cyclic residue. -/
lemma groupLabel_fiber (width : Nat) (problem : KnownOrderProblem G) [NeZero problem.order]
    (seed : G) (capacity : problem.order ≤ 2 ^ width) (input : SecretInput problem)
    (branch : Branch width) (residue : ZMod problem.order) :
    groupLabel width problem seed branch = cyclicGroupLabel width problem seed capacity residue ↔
      (branch.1.val : ZMod problem.order) - input.secret * (branch.2.val : ZMod problem.order) =
        residue := by
  have values :
      groupLabel width problem seed branch =
          cyclicGroupLabel width problem seed capacity residue ↔
        (groupLabel width problem seed branch).val =
          (cyclicGroupLabel width problem seed capacity residue).val := Subtype.ext_iff
  rw [values]
  unfold cyclicGroupLabel
  rw [selectedGroupLabel_value]
  change seed * problem.toSourceScope.oracleMultiplier branch.1.val branch.2.val =
    seed * problem.generator ^ residue.val ↔ _
  rw [mul_left_cancel_iff]
  exact oracleMultiplier_residue problem input branch.1.val branch.2.val residue

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
