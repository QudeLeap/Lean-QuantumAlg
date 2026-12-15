/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Quadratic
import all QuantumAlg.Core.Base.Gate.Effect.BasisSlice
import Mathlib.Analysis.Matrix.Hermitian

/-! # Complete recorded matrix observations on a fixed physical source label -/

namespace QuantumAlg.Execution

open scoped BigOperators ComplexOrder

noncomputable section

attribute [local instance] Classical.decEq

private lemma hermitian_matrix_of_quadratic_agreement {R : Register}
    (left right : HilbertOperator R) (leftHermitian : left.IsHermitian)
    (rightHermitian : right.IsHermitian) (agrees : ∀ vector : HilbertVector R,
      HilbertOperator.quadraticWeight left vector =
        HilbertOperator.quadraticWeight right vector) :
    left = right := by
  have leftSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr leftHermitian
  have rightSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr rightHermitian
  apply Matrix.toEuclideanLin.injective
  apply (ext_inner_map _ _).mp
  intro vector
  rw [leftSymmetric vector vector, rightSymmetric vector vector,
    ← leftSymmetric.coe_re_inner_self_apply vector,
    ← rightSymmetric.coe_re_inner_self_apply vector]
  exact congrArg (fun re : ℝ => (re : ℂ)) (agrees vector)

private lemma quadratic_weight_sandwich {R : Register} (operator effect : HilbertOperator R)
    (vector : NormalizedVector R) :
    HilbertOperator.quadraticWeight (operator.conjTranspose * effect * operator) vector =
      HilbertOperator.quadraticWeight effect (operator.applyVec vector) := by
  let outer := (DensityOperator.ofPure vector).matrix
  have source : ((operator.conjTranspose * effect * operator) * outer).trace.re =
      HilbertOperator.quadraticWeight (operator.conjTranspose * effect * operator) vector :=
    raw_outer_quadratic _ _
  have moved : ((operator.conjTranspose * effect * operator) * outer).trace =
      (effect * (operator * outer * operator.conjTranspose)).trace := by
    calc
      _ = (operator.conjTranspose * (effect * (operator * outer))).trace := by
        simp only [mul_assoc]
      _ = ((effect * (operator * outer)) * operator.conjTranspose).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc]
  exact source.symm.trans ((congrArg Complex.re moved).trans
    (weighted_sandwich_pure effect operator vector))

private lemma sum_operator_quadratic {R : Register} {Index : Type} [Fintype Index]
    (operator : Index → HilbertOperator R) (vector : HilbertVector R) :
    HilbertOperator.quadraticWeight (∑ index, operator index) vector =
      ∑ index, HilbertOperator.quadraticWeight (operator index) vector := by
  let outer := Matrix.vecMulVec (fun index => vector index) (fun index => star (vector index))
  have expand : HilbertOperator.quadraticWeight (∑ index, operator index) vector =
      ((∑ index, operator index) * outer).trace.re := (raw_outer_quadratic _ _).symm
  rw [expand, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro index _
  exact raw_outer_quadratic (operator index) vector

private lemma retained_dual_matrix {Original First Last Result : Type}
    [Fintype Original] [Fintype First] [Fintype Last] [Fintype Result] [DecidableEq Result]
    {R : Register}
    (transition : ExecutionState Original R → ExecutionState Result R)
    (record : Original → First → Last → Result)
    (operator : Original → First → Last → HilbertOperator R)
    (effects : Result → Effect R) (pulled : Original → Effect R)
    (blocks : ∀ state result, ((transition state).block result).matrix =
      ∑ original, ∑ first, ∑ last,
        if record original first last = result then
          operator original first last * (state.block original).matrix *
            (operator original first last).conjTranspose else 0)
    (weight : ∀ state, (transition state).effectWeight effects = state.effectWeight pulled)
    (original : Original) :
    (pulled original).matrix = ∑ first, ∑ last,
      (operator original first last).conjTranspose *
        (effects (record original first last)).matrix * operator original first last := by
  let matrix := (pulled original).matrix
  let chosen := fun first last => effects (record original first last)
  let term := fun first last =>
    (operator original first last).conjTranspose *
      (chosen first last).matrix * operator original first last
  have positive : (∑ first, ∑ last, term first last).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro first _
    apply Matrix.posSemidef_sum
    intro last _
    exact (chosen first last).positive.conjTranspose_mul_mul_same _
  apply hermitian_matrix_of_quadratic_agreement matrix _ (pulled original).positive.isHermitian
    positive.isHermitian
  intro vector
  rw [sum_operator_quadratic]
  have pure (input : NormalizedVector R) :
      HilbertOperator.quadraticWeight matrix input =
        ∑ first, ∑ last, HilbertOperator.quadraticWeight (term first last) input := by
    refine (retained_quadratic_pure_two (Classical.decEq _) transition record operator effects
      pulled blocks weight original input).trans ?_
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro last _
    exact (quadratic_weight_sandwich (operator original first last)
      (chosen first last).matrix input).symm
  have raw := quadratic_sum_two_of_normalized matrix term (fun _ _ => (1 : HilbertOperator R))
    (fun input => by simpa only [HilbertOperator.one_applyVec] using pure input) vector
  simp only [HilbertOperator.one_applyVec] at raw
  exact raw.trans (Finset.sum_congr rfl fun first _ =>
    (sum_operator_quadratic (term first) vector).symm)


private lemma physical_slice_dual_entry {Physical Source : Register}
    {First Last : Type} [Fintype First] [Fintype Last]
    (effect : Effect (Physical.prod Source)) (observed : First → Last → Effect
      (Physical.prod Source))
    (operator : First → Last → HilbertOperator (Physical.prod Source))
    (formula : effect.matrix = ∑ first, ∑ last,
      (operator first last).conjTranspose *
        (observed first last).matrix * operator first last)
    (label : Physical.Index) (left right : Source.Index) :
    (effect.basisSliceEffect label).matrix left right = ∑ first, ∑ last,
      ((operator first last).conjTranspose *
        (observed first last).matrix * operator first last) (label, left) (label, right) := by
  change effect.matrix (label, left) (label, right) = _
  rw [formula]
  simp only [Matrix.sum_apply]


private lemma event_column_cross {R : Register} (operator : HilbertOperator R)
    (observed : Bool) (left right leftOutput rightOutput : R.Index)
    (leftWeight rightWeight : ℂ)
    (leftColumn : ∀ row, operator row left = if row = leftOutput then leftWeight else 0)
    (rightColumn : ∀ row, operator row right = if row = rightOutput then rightWeight else 0) :
    (operator.conjTranspose *
      (if observed = true then Effect.one R else Effect.zero R).matrix * operator)
        left right =
      if observed = true ∧ leftOutput = rightOutput then star leftWeight * rightWeight
      else 0 := by
  by_cases selected : observed = true
  · simp only [selected, ite_true, true_and, Effect.one, mul_one]
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, leftColumn]
    rw [Finset.sum_eq_single leftOutput]
    · simp only [ite_true, rightColumn, mul_ite, mul_zero]
    · intro row _ different
      simp only [different, ite_false, star_zero, zero_mul]
    · simp
  · simp [Bool.eq_false_of_not_eq_true selected, Effect.zero]

end

end QuantumAlg.Execution
