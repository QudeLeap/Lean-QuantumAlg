/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Operator
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.InPlace.Mathematics
import all QuantumAlg.Util.EllipticCurve.Representation

/-! # The sparse numerical output carries the original affine prefix forward -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open GenericPointAddition.InPlace.PointSemantics Window.Source

noncomputable section

private lemma sparse_prefix_affine_zero {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth)
    (domain : rawOffsetDomain witness value)
    (good : originalFirstGoodEvent witness value branch = true) :
    sparsePrefixAffine witness value branch 0 = (rawOffsetAffineData witness value).2 := by
  apply AffinePoint.toGroupPoint_injective
  have grouped := sparse_prefix_affine_group witness value branch 0 (Nat.zero_le _) domain good
  simpa only [sparsePrefixGroup, ExceptionalOffsetAveraging.prefixMultiplier, List.take_zero,
    List.foldl_nil, mul_one] using grouped

private lemma mul_prefix_multiplier_succ {G Branch : Type} [Group G]
    (count : Nat) (selection : Branch → Fin count → Bool) (addend : Fin count → G)
    (seed : G) (branch : Branch) (position : Fin count) :
    seed * ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch
        (position.val + 1) =
      if selection branch position then
        (seed * ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch
          position.val) * addend position
      else seed * ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch
        position.val := by
  rw [ExceptionalOffsetAveraging.prefixMultiplier_succ count selection addend branch
    position.val position.isLt]
  by_cases active : selection branch position = true
  · simp only [active, ite_true, mul_assoc]
  · simp [active]

private lemma sparse_prefix_group_succ {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth) :
    sparsePrefixGroup witness value branch (position.val + 1) =
      if originalWindowSelected (scalarWidth + 4) branch position then
        sparsePrefixGroup witness value branch position.val *
          originalWindowAddend (totalBits := scalarWidth + 4) witness branch position
      else sparsePrefixGroup witness value branch position.val := by
  unfold sparsePrefixGroup
  exact mul_prefix_multiplier_succ _
    (originalWindowSelected (scalarWidth + 4))
    (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
    (rawOffsetAffineData witness value).2.toGroupPoint branch position

private lemma encode_generic_addition {p : Nat} (E : PrimeFieldShortWeierstrass p)
    [Fact p.Prime] {α : Type} (encode : ZMod p → α) (first selected next : AffinePoint E)
    (gone : first.toGroupPoint ≠ selected.toGroupPoint)
    (inverse : first.toGroupPoint ≠ selected.toGroupPoint⁻¹)
    (group : next.toGroupPoint = first.toGroupPoint * selected.toGroupPoint) :
    (encode (genericAddX E first selected), encode (genericAddY E first selected)) =
      (encode next.x, encode next.y) := by
  have legal := forwardDomain_of_group_conditions E first selected gone inverse
  have same : genericAddPoint E first selected legal = next :=
    AffinePoint.toGroupPoint_injective
      ((genericAddPoint_toGroupPoint E first selected legal).trans group.symm)
  exact congrArg (fun point : AffinePoint E => (encode point.x, encode point.y)) same

private lemma coordinates_of_addend {capacity : Nat} (curve : CurveSpec capacity)
    (first selected next : AffinePoint curve.curve)
    (gone : first.toGroupPoint ≠ selected.toGroupPoint)
    (inverse : first.toGroupPoint ≠ selected.toGroupPoint⁻¹)
    (group : next.toGroupPoint = first.toGroupPoint * selected.toGroupPoint) :
    Inputs.pointAdditionWords curve first selected =
      (coordinateWord curve next.x, coordinateWord curve next.y) := by
  let : Fact curve.field.modulus.Prime := ⟨curve.curve.prime⟩
  exact encode_generic_addition curve.curve (coordinateWord curve) first selected next
    gone inverse group

private lemma inactive_point_words {capacity : Nat} (curve : CurveSpec capacity)
    (first next : AffinePoint curve.curve) (same : next.toGroupPoint = first.toGroupPoint) :
    (coordinateWord curve first.x, coordinateWord curve first.y) =
      (coordinateWord curve next.x, coordinateWord curve next.y) := by
  have equal : next = first := AffinePoint.toGroupPoint_injective same
  subst next
  rfl

private def PrefixWordAgreement {capacity count : Nat}
    {curve : CurveSpec capacity} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (next : AffinePoint curve.curve) : Prop :=
  WindowProgramData.pointPredictionWords math =
    (coordinateWord curve next.x, coordinateWord curve next.y)

attribute [local irreducible] Inputs.pointAdditionWords coordinateWord

private lemma prefix_word_agreement_of_group {capacity count : Nat}
    {curve : CurveSpec capacity} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch)
    (next : AffinePoint curve.curve)
    (different : math.selection math.branch math.step = true →
      math.first.toGroupPoint ≠ math.selected.toGroupPoint ∧
      math.first.toGroupPoint ≠ math.selected.toGroupPoint⁻¹)
    (advance : next.toGroupPoint =
      if math.selection math.branch math.step then math.first.toGroupPoint *
        math.selected.toGroupPoint
      else math.first.toGroupPoint) :
    PrefixWordAgreement math next := by
  unfold PrefixWordAgreement WindowProgramData.pointPredictionWords
  by_cases active : math.selection math.branch math.step = true
  · have addition := advance.trans (ite_eq_left active)
    exact (ite_eq_left active).trans (coordinates_of_addend curve math.first math.selected next
      (different active).1 (different active).2 addition)
  · have inactive := advance.trans (ite_eq_right active)
    exact (ite_eq_right active).trans (inactive_point_words curve math.first next inactive)

private lemma exclusions_transport {G : Type} [Group G]
    {point prior chosen addend : G} (prefixEq : point = prior) (chosenEq : chosen = addend)
    (good : prior ≠ addend ∧ prior ≠ addend⁻¹) : point ≠ chosen ∧ point ≠ chosen⁻¹ :=
  ⟨fun same => good.1 (prefixEq.symm.trans (same.trans chosenEq)),
    fun same => good.2 (prefixEq.symm.trans (same.trans (congrArg Inv.inv chosenEq)))⟩

private lemma advance_transport {G : Type} [Group G]
    {point prior chosen addend next successor : G} (active : Bool)
    (prefixEq : point = prior) (nextEq : next = successor)
    (value : successor = if active then prior * addend else prior)
    (chosenEq : active = true → chosen = addend) :
    next = if active then point * chosen else point := by
  by_cases used : active = true
  · exact nextEq.trans ((value.trans (ite_eq_left used)).trans
      ((congrArg₂ (· * ·) prefixEq (chosenEq used)).symm.trans (ite_eq_left used).symm))
  · exact nextEq.trans ((value.trans (ite_eq_right used)).trans
      (prefixEq.symm.trans (ite_eq_right used).symm))

attribute [local irreducible] sparsePrefixAffine sparsePrefixGroup Sampling.chronologicalIndex

private def PrefixStepAdmissible {capacity count : Nat} {curve : CurveSpec capacity}
    {Branch : Type} (math : FixedWindowColumnMathData curve count Branch) : Prop :=
  math.selection math.branch math.step = true →
    math.first.toGroupPoint ≠ math.selected.toGroupPoint ∧
      math.first.toGroupPoint ≠ math.selected.toGroupPoint⁻¹

private def PrefixStepAdvance {capacity count : Nat} {curve : CurveSpec capacity}
    {Branch : Type} (math : FixedWindowColumnMathData curve count Branch)
    (next : AffinePoint curve.curve) : Prop :=
  next.toGroupPoint =
    if math.selection math.branch math.step then math.first.toGroupPoint *
      math.selected.toGroupPoint
    else math.first.toGroupPoint

section ChronologicalPrefix

variable {capacity scalarWidth : Nat}
  (witness : Input.Witness capacity scalarWidth)
  (value : CShape.Value (PointEquality.RawPointShape capacity))
  (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
  (control work : Bool) (address : Address)
  (domain : rawOffsetDomain witness value)
  (good : originalFirstGoodEvent witness value branch = true)
  (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)

include domain good large

private lemma sparse_chronological_step_admissible :
    PrefixStepAdmissible (chronologicalMathData witness value branch position control work
      address) := by
  intro active
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  have first :=
    sparse_prefix_affine_group witness value branch position.val position.isLt.le domain good
  let math := chronologicalMathData witness value branch position control work address
  have chosen : math.selected.toGroupPoint =
      originalWindowAddend (totalBits := scalarWidth + 4) witness branch position :=
    originalWindowSelectedData_group witness large branch index active
  have goodOffset := (original_first_offset_group_facts witness value domain branch good).1
  apply exclusions_transport first chosen
  simpa only [sparsePrefixGroup] using goodOffset position active

private lemma sparse_chronological_step_advance :
    PrefixStepAdvance (chronologicalMathData witness value branch position control work address)
      (sparsePrefixAffine witness value branch (position.val + 1)) := by
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  let active := originalWindowSelected (scalarWidth + 4) branch position
  have first :=
    sparse_prefix_affine_group witness value branch position.val position.isLt.le domain good
  have after := sparse_prefix_affine_group witness value branch (position.val + 1)
    (Nat.succ_le_of_lt position.isLt) domain good
  have step := sparse_prefix_group_succ witness value branch position
  let math := chronologicalMathData witness value branch position control work address
  have chosen (used : active = true) : math.selected.toGroupPoint =
      originalWindowAddend (totalBits := scalarWidth + 4) witness branch position :=
    originalWindowSelectedData_group witness large branch index used
  exact advance_transport active first after step chosen

private lemma sparse_chronological_output_words :
    let math := chronologicalMathData witness value branch position control work address
    let next := sparsePrefixAffine witness value branch (position.val + 1)
    PrefixWordAgreement math next :=
  prefix_word_agreement_of_group _ _
    (sparse_chronological_step_admissible witness value branch position control work address
      domain good large)
    (sparse_chronological_step_advance witness value branch position control work address
      domain good large)

end ChronologicalPrefix

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
