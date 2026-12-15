/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Stream
import all QuantumAlg.Core.Execution.Reference.Probability
import all QuantumAlg.Util.PMF.VectorMass
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Amplification

/-! # The actual calibrated prefix projects to the source independent vector distribution -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma prefixProduct {M : Type} [CommMonoid M] {count capacity : Nat}
    (within : count ≤ capacity) (factor : Fin capacity → M) :
    (∏ slot : Fin capacity, if slot.val < count then factor slot else 1) =
      ∏ index : Fin count, factor (Fin.castLE within index) := by
  let padded := count + (capacity - count)
  let indexing : Fin padded ≃ Fin capacity := finCongr (Nat.add_sub_of_le within)
  let term := fun slot : Fin capacity => if slot.val < count then factor slot else 1
  calc
    _ = ∏ index : Fin padded, term (indexing index) := (indexing.prod_comp term).symm
    _ = _ := by
      unfold padded
      rw [Fin.prod_univ_add]
      have skipped (index : Fin (capacity - count)) :
          term (indexing (Fin.natAdd count index)) = 1 := by
        unfold term
        apply ite_eq_right
        change ¬ count + index.val < count
        omega
      simp only [skipped, Finset.prod_const_one, mul_one]
      apply Finset.prod_congr rfl
      intro index _
      have same : indexing (Fin.castAdd (capacity - count) index) =
          Fin.castLE within index := Fin.ext rfl
      rw [same]
      exact ite_eq_left index.isLt

variable {ctx : RuntimeCtx .quantum} {Outcome : Type} [Fintype Outcome] [Inhabited Outcome]
    {count capacity : Nat} (within : count ≤ capacity)
    (read : Store ctx → Fin capacity → Outcome)

private def observedPrefix (store : Store ctx) : List.Vector Outcome count :=
  List.Vector.ofFn (fun index : Fin count => read store (Fin.castLE within index))

private def paddedOutcomes (wanted : List.Vector Outcome count) (slot : Fin capacity) : Outcome :=
  if live : slot.val < count then wanted.get ⟨slot.val, live⟩ else default

omit [Fintype Outcome] in
private lemma paddedOutcomes_castLE (wanted : List.Vector Outcome count) (index : Fin count) :
    paddedOutcomes wanted (Fin.castLE within index) = wanted.get index := by
  unfold paddedOutcomes
  have live : (Fin.castLE within index).val < count := index.isLt
  rw [dite_eq_left live]
  exact congrArg wanted.get (Fin.ext rfl)

omit [Fintype Outcome] in
private lemma prefixIndicators (store : Store ctx) (wanted : List.Vector Outcome count) :
    (∏ slot : Fin capacity, if slot.val < count then
      (if read store slot = paddedOutcomes wanted slot then (1 : ℂ) else 0) else 1) =
      if observedPrefix within read store = wanted then 1 else 0 := by
  rw [prefixProduct within]
  simp only [paddedOutcomes_castLE]
  by_cases equal : observedPrefix within read store = wanted
  · rw [ite_eq_left equal]
    apply Finset.prod_eq_one
    intro index _
    have actual := congrArg (fun vector : List.Vector Outcome count => vector.get index) equal
    have same : read store (Fin.castLE within index) = wanted.get index := by
      simpa only [observedPrefix, List.Vector.get_ofFn] using actual
    exact ite_eq_left same
  · rw [ite_eq_right equal]
    have different : ∃ index : Fin count, read store (Fin.castLE within index) ≠
        wanted.get index := by
      by_contra allSame
      apply equal
      apply List.Vector.ext
      intro index
      simp only [observedPrefix, List.Vector.get_ofFn]
      by_contra differs
      exact allSame ⟨index, differs⟩
    obtain ⟨index, different⟩ := different
    exact Finset.prod_eq_zero (Finset.mem_univ index) (ite_eq_right different)

omit [Fintype Outcome] in
/-- The actual retained prefix, with its reference, gives the source product PMF. -/
lemma paidPrefix_toPMF [Finite Outcome] {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (initial : State ctx Reference H) (final : State ctx Reference K)
    (initialNormalized : initial.IsNormalized) (finalNormalized : final.IsNormalized)
    (probability : PMF Outcome)
    (productLaw : ∀ (wanted : Fin capacity → Outcome) (left right : Reference.Index),
      ExecutionState.referenceFiberSum final
        (fun entry _ => ∏ slot : Fin capacity, if slot.val < count then
          if read entry.1 slot = wanted slot then 1 else 0 else (1 : ℂ)) left right =
      ExecutionState.referenceFiberSum initial
        (fun _ _ => ∏ slot : Fin capacity, if slot.val < count then
          ((probability (wanted slot)).toReal : ℂ) else 1) left right) :
    (final.toPMF finalNormalized).map (fun entry => observedPrefix within read entry.1) =
      PMF.independentReplicateVector probability count := by
  apply ExecutionState.toPMF_map_eq_of_referenceFiberSum initial final initialNormalized
    finalNormalized _ _
  intro vector left right
  have law := productLaw (paddedOutcomes vector) left right
  have observed := prefixIndicators within read
  simp only [observed] at law
  refine law.trans ?_
  apply congrArg (fun coefficient : ℂ =>
    ExecutionState.referenceFiberSum initial (fun _ _ => coefficient) left right)
  rw [prefixProduct within, PMF.independentReplicateVector_toReal_prod, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro index _
  rw [paddedOutcomes_castLE]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
