/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Offset.Pool
import Mathlib.Data.List.ProdSigma

/-! # Fixed signed-load multiplicities from the three existing integer intervals -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan

private lemma sum_map_constant_add {α : Type} (f : α → Nat) (constant : Nat)
    (items : List α) :
    (items.map (fun value => constant + f value)).sum =
      items.length * constant + (items.map f).sum := by
  induction items with
  | nil => simp
  | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega

private lemma sum_pair_product {α β : Type} (f : α → Nat) (g : β → Nat)
    (left : List α) (right : List β) :
    ((left ×ˢ right).map (fun pair => f pair.1 + g pair.2)).sum =
      right.length * (left.map f).sum + left.length * (right.map g).sum := by
  induction left with
  | nil => simp
  | cons a _ ih =>
      simp only [List.product_cons, List.map_append, List.map_map, List.sum_append,
        Function.comp_def, sum_map_constant_add, ih, List.length_cons, List.map_cons,
        List.sum_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

private lemma sum_offset_product (steps : Int → Nat) (r s t : Nat) :
    ((NumberTheory.coefficientOffsetList3 (r, s, t)).map (offsetSteps steps)).sum =
      let left := NumberTheory.centeredIntegerList r
      let middle := NumberTheory.centeredIntegerList s
      let right := NumberTheory.centeredIntegerList t
      right.length * (middle.length * (left.map steps).sum +
        left.length * (middle.map steps).sum) +
        (left.length * middle.length) * (right.map steps).sum := by
  let left := NumberTheory.centeredIntegerList r
  let middle := NumberTheory.centeredIntegerList s
  let right := NumberTheory.centeredIntegerList t
  unfold NumberTheory.coefficientOffsetList3
  rw [List.map_map]
  change (((left ×ˢ middle) ×ˢ right).map
    (fun entry => (steps entry.1.1 + steps entry.1.2) + steps entry.2)).sum = _
  calc
    _ = right.length * ((left ×ˢ middle).map (fun pair => steps pair.1 + steps pair.2)).sum +
        (left ×ˢ middle).length * (right.map steps).sum :=
      sum_pair_product (fun pair => steps pair.1 + steps pair.2) steps (left ×ˢ middle) right
    _ = _ := by rw [sum_pair_product steps steps left middle, List.length_product]

private lemma centered42_positive :
    ((NumberTheory.centeredIntegerList 42).map positiveSteps).sum = 903 := by decide

private lemma centered34_positive :
    ((NumberTheory.centeredIntegerList 34).map positiveSteps).sum = 595 := by decide

private lemma centered42_negative :
    ((NumberTheory.centeredIntegerList 42).map negativeSteps).sum = 903 := by decide

private lemma centered34_negative :
    ((NumberTheory.centeredIntegerList 34).map negativeSteps).sum = 595 := by decide

/-- The exact existing list has this many increments across its three axes. -/
lemma offsets_positiveSteps :
    (offsets.toList.map (offsetSteps positiveSteps)).sum = 11278533 := by
  rw [offsets, NumberTheory.toList_coefficientOffsetVector3,
    NumberTheory.nearestPlaneCoefficientBounds3, sum_offset_product]
  simp only [NumberTheory.length_centeredIntegerList, centered42_positive, centered34_positive]

/-- The symmetric existing list has the same number of decrements. -/
lemma offsets_negativeSteps :
    (offsets.toList.map (offsetSteps negativeSteps)).sum = 11278533 := by
  rw [offsets, NumberTheory.toList_coefficientOffsetVector3,
    NumberTheory.nearestPlaneCoefficientBounds3, sum_offset_product]
  simp only [NumberTheory.length_centeredIntegerList, centered42_negative, centered34_negative]

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model]

/-- Keep each native coordinate while compressing the complete actual finite box. -/
lemma runtimeOffsets_closed_counts (width modulus : Nat) :
    runtimeOffsetsEnvelope model width modulus offsets.toList =
      ResourcePool.scale 404685 (fixedSlotPool width modulus) +
        ResourcePool.scale 11278533 (incrementPool width) +
        ResourcePool.scale 11278533 (decrementPool width) := by
  have length : offsets.toList.length = 404685 :=
    offsets.toList_length.trans NumberTheory.nearestPlaneCoefficientBounds3_work
  rw [runtimeOffsetsEnvelope_eq_counts, length, offsets_positiveSteps, offsets_negativeSteps]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan
