/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.ClassicalPool.Literal

/-! # Scalar arithmetic for the two actual paid streams and reused measured rows -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

private lemma countList_card {model : ExecutionModel}
    (counts : List (Resource.Event model × Nat)) :
    (ResourcePool.ofCounts counts).card = (counts.map Prod.snd).sum := by
  induction counts with
  | nil => rfl
  | cons entry rest earlier =>
      simp only [ResourcePool.ofCounts_cons, ResourcePool.singleton, Multiset.card_add,
        Multiset.card_replicate, List.map_cons, List.sum_cons, earlier]

private lemma multiply_card (width : Nat) :
    (NativePower.multiplyEnvelope Model width).card = 3 := rfl

private lemma row_card (width : Nat) :
    (Row.rowClassicalBudget (oracles := .empty) (services := .empty) width).card =
      2 * width + 13 := by
  simp only [Row.rowClassicalBudget, Row.preparationClassicalBudget,
    Capacity.capacityClassicalBudget, codeClassicalBudget, ConstantWord.envelope,
    ConstantWord.bitEnvelope, ResourcePool.scale, Multiset.card_add, Multiset.card_nsmul,
    countList_card, multiply_card, ResourcePool.singleton, Multiset.card_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma clean_card (width : Nat) :
    (Clean.cleanClassicalBudget (oracles := .empty) (services := .empty) (width + 1)).card =
      2 * (width + 1) * (2 * (width + 1) + 13) + 5 := by
  simp only [Clean.cleanClassicalBudget, Negative.negativeClassicalBudget,
    Negative.negativePrefixBudget, row_card, countList_card, Multiset.card_add,
    Multiset.card_nsmul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private def preparedCap (width : Nat) : Nat :=
  1 + (30 * width + 72 + (2 * width * (2 * width + 13) + 5))

private lemma prepared_card_le (width : Nat) :
    (ResourcePool.singleton (model := Model)
      (.classicalOperation (BitWord.selectedCoordinate (.wordUnary .copy (width + 1)))) +
      Prepared.preparedClassicalBudget (oracles := .empty) (services := .empty) (width + 1)).card
        ≤ preparedCap (width + 1) := by
  simp only [Prepared.preparedClassicalBudget, Multiset.card_add, clean_card,
    ResourcePool.singleton, Multiset.card_replicate, preparedCap]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Native.Shared.checkedInverseEnvelope_card_le Model (width + 1)) _) 1

private lemma suffix_card_le (width bits : Nat) :
    (Stream.suffixClassicalBudget (width + 1) bits bits 0).card ≤
      bits * preparedCap (width + 1) + Nat.choose bits 2 * 3 := by
  rw [Stream.suffixClassicalBudget_eq_closed (complete := Nat.zero_add bits)]
  simp only [Multiset.card_add, Multiset.card_nsmul, multiply_card]
  have prepared := prepared_card_le width
  simp only [Multiset.card_add] at prepared
  exact Nat.add_le_add_right (Nat.mul_le_mul_left bits prepared) _

/-- Both selected exponent streams, the separate inverse, packing and reload are paid. -/
def memberClassicalCountLimit (m ell width : Nat) : Nat :=
  (m + 2 * ell) * preparedCap width + (Nat.choose (ell + m) 2 + Nat.choose ell 2) * 3 +
      (30 * width + 74) + 3

lemma member_classical_card_le (m ell width : Nat) :
    (Member.Trial.roundClassicalBudget m ell (width + 1)).card ≤
      memberClassicalCountLimit m ell (width + 1) := by
  have first := suffix_card_le width (ell + m)
  have second := suffix_card_le width ell
  have inverse := Native.Shared.checkedInverseEnvelope_card_le
    ShortDLP.CompiledMAU.Recycling.model (width + 1)
  have reduced : (Reduce.Native.reductionEvents Model (width + 1) (width + 1)).length = 2 :=
    rfl
  have reload : (Preparation.seedClassicalTrace (width + 1)).length = 2 := rfl
  simp only [Member.Trial.roundClassicalBudget, Member.programClassicalBudget,
    Member.inversePreparationBudget, Multiset.card_add, ResourcePool.ofList, Multiset.coe_card,
    ResourcePool.singleton, Multiset.card_replicate, reduced, reload]
  rw [Nat.add_mul] at first
  unfold memberClassicalCountLimit
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
