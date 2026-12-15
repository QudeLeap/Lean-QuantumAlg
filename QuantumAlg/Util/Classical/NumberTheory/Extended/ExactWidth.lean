/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Classical.NumberTheory.Extended.Bounds
import all QuantumAlg.Util.Classical.NumberTheory.Extended.Trajectory

/-! # Exact native coefficient width of the original extended-Euclidean recurrence -/

namespace QuantumAlg.ClassicalAlgorithms.NumberTheory.XGCD

private def Opposite (current previous : Int) : Prop :=
  (0 ≤ current ∧ previous ≤ 0) ∨ (current ≤ 0 ∧ 0 ≤ previous)

private lemma opposite_update {current previous : Int} (quotient : Nat)
    (opposite : Opposite current previous) :
    Opposite (previous - (quotient : Int) * current) current ∧
      (previous - (quotient : Int) * current).natAbs =
        previous.natAbs + quotient * current.natAbs := by
  have nonnegative : 0 ≤ (quotient : Int) := Int.natCast_nonneg _
  rcases opposite with ⟨currentNonneg, previousNonpos⟩ | ⟨currentNonpos, previousNonneg⟩
  · have productNonneg := mul_nonneg nonnegative currentNonneg
    have nextNonpos := sub_nonpos.mpr (previousNonpos.trans productNonneg)
    refine ⟨Or.inr ⟨nextNonpos, currentNonneg⟩, ?_⟩
    have arithmetic :
        ((previous - (quotient : Int) * current).natAbs : Int) =
          (previous.natAbs : Int) + (quotient : Int) * (current.natAbs : Int) := by
      rw [Int.ofNat_natAbs_of_nonpos nextNonpos,
        Int.ofNat_natAbs_of_nonpos previousNonpos, Int.natAbs_of_nonneg currentNonneg]
      ring
    exact_mod_cast arithmetic
  · have productNonpos := mul_nonpos_of_nonneg_of_nonpos nonnegative currentNonpos
    have nextNonneg := sub_nonneg.mpr (productNonpos.trans previousNonneg)
    refine ⟨Or.inl ⟨nextNonneg, currentNonpos⟩, ?_⟩
    have arithmetic :
        ((previous - (quotient : Int) * current).natAbs : Int) =
          (previous.natAbs : Int) + (quotient : Int) * (current.natAbs : Int) := by
      rw [Int.natAbs_of_nonneg nextNonneg, Int.natAbs_of_nonneg previousNonneg,
        Int.ofNat_natAbs_of_nonpos currentNonpos]
      ring
    exact_mod_cast arithmetic

private def columnMass (first second : Nat) (current previous : Int) : Nat :=
  first * previous.natAbs + second * current.natAbs

private def ColumnBound (bound first second : Nat) (current previous : Int) : Prop :=
  Opposite current previous ∧ columnMass first second current previous ≤ bound ∧
    current.natAbs ≤ bound ∧ previous.natAbs ≤ bound

private lemma column_next {bound first second : Nat} {current previous : Int}
    (active : 0 < first) (bounded : ColumnBound bound first second current previous) :
    ColumnBound bound (second % first) first
      (previous - ((second / first : Nat) : Int) * current) current := by
  obtain ⟨orientation, retainedMass, prior, _⟩ := bounded
  let quotient := second / first
  let next := previous - (quotient : Int) * current
  obtain ⟨nextOrientation, magnitudes⟩ := opposite_update quotient orientation
  have massPreserved :
      columnMass (second % first) first next current = columnMass first second current previous :=
    calc
      _ = (second % first) * current.natAbs +
          first * (previous.natAbs + quotient * current.natAbs) := by
        exact congrArg (fun n => (second % first) * current.natAbs + first * n) magnitudes
      _ = first * previous.natAbs + (second % first + first * quotient) * current.natAbs := by
        ring
      _ = _ := congrArg (fun total => first * previous.natAbs + total * current.natAbs)
        (Nat.mod_add_div second first)
  have massBound := massPreserved.le.trans retainedMass
  have scaled : next.natAbs ≤ first * next.natAbs := Nat.le_mul_of_pos_left _ active
  have within : first * next.natAbs ≤ columnMass (second % first) first next current :=
    Nat.le_add_left _ _
  exact ⟨nextOrientation, massBound, scaled.trans (within.trans massBound), prior⟩

private def StateBound (bound : Nat) (state : State) : Prop :=
  ColumnBound bound state.first state.second state.firstLeftCoefficient
      state.secondLeftCoefficient ∧
    ColumnBound bound state.first state.second state.firstRightCoefficient
      state.secondRightCoefficient

private lemma initial_bounded {width : Nat} (input : Input width) :
    StateBound (max 1 (max input.left.val input.right.val)) (initialState input) := by
  let bound := max 1 (max input.left.val input.right.val)
  have one : 1 ≤ bound := Nat.le_max_left _ _
  have left : input.left.val ≤ bound := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have right : input.right.val ≤ bound := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  change StateBound bound (initialState input)
  simp [StateBound, ColumnBound, Opposite, columnMass, initialState, one, left, right]

private lemma StateBound.magnitude {bound : Nat} {state : State}
    (bounded : StateBound bound state) : state.coefficientMagnitude ≤ bound :=
  max_le (max_le bounded.1.2.2.1 bounded.2.2.2.1)
    (max_le bounded.1.2.2.2 bounded.2.2.2.2)

private lemma StateBound.step {bound : Nat} {state : State} (active : state.first ≠ 0)
    (bounded : StateBound bound state) : StateBound bound (step state) :=
  ⟨column_next (Nat.pos_of_ne_zero active) bounded.1,
    column_next (Nat.pos_of_ne_zero active) bounded.2⟩

private lemma trajectory_bound (fuel : Nat) {bound : Nat} (state : State)
    (bounded : StateBound bound state) :
    stateListCoefficientMagnitude (path fuel state ++ [run fuel state]) ≤ bound := by
  induction fuel generalizing state with
  | zero => simpa [path, run, stateListCoefficientMagnitude] using bounded.magnitude
  | succ fuel earlier =>
      by_cases stopped : state.first = 0
      · simpa [path, run, stopped, stateListCoefficientMagnitude] using bounded.magnitude
      · simp only [run, path, ite_eq_right stopped, List.cons_append]
        change max state.coefficientMagnitude
          (stateListCoefficientMagnitude (path fuel (step state) ++ [run fuel (step state)]))
            ≤ bound
        exact max_le bounded.magnitude (earlier (step state) (bounded.step stopped))

private lemma executionCoefficientBound_upper (width : Nat) :
    executionCoefficientBound width ≤ max 1 (2 ^ width - 1) := by
  unfold executionCoefficientBound
  apply Finset.sup_le
  intro pair _member
  let input : Input width := ⟨pair.1, pair.2⟩
  have left : input.left.val ≤ 2 ^ width - 1 := by
    have fits := input.left.isLt
    omega
  have right : input.right.val ≤ 2 ^ width - 1 := by
    have fits := input.right.isLt
    omega
  have bounded := trajectory_bound (Euclid.gcdFuel width) (initialState input)
    (initial_bounded input)
  exact bounded.trans (max_le (Nat.le_max_left _ _)
    ((max_le left right).trans (Nat.le_max_right _ _)))

private lemma one_le_executionCoefficientBound (width : Nat) :
    1 ≤ executionCoefficientBound width := by
  let zero : Word width := ⟨0, fixedWidthModulus_pos width⟩
  let input : Input width := ⟨zero, zero⟩
  have visited : initialState input ∈ executionStates input :=
    xgcdRun_initial_mem_executionStates input 0 (Nat.zero_le _)
  have bounded := xgcdExecutionState_coefficientMagnitude_le_bound input visited
  exact (State.firstLeftCoefficient_natAbs_le_coefficientMagnitude (initialState input)).trans
    bounded

private lemma maximalWord_le_executionCoefficientBound (width : Nat) :
    2 ^ width - 1 ≤ executionCoefficientBound width := by
  cases width with
  | zero => simpa only [pow_zero, Nat.sub_self] using Nat.zero_le (executionCoefficientBound 0)
  | succ width =>
      have positive : 0 < (2 : Nat) ^ width := by positivity
      have capacity : 1 < (2 : Nat) ^ (width + 1) := by rw [pow_succ]; omega
      let left : Word (width + 1) := ⟨1, capacity⟩
      let right : Word (width + 1) := ⟨2 ^ (width + 1) - 1, by omega⟩
      let input : Input (width + 1) := ⟨left, right⟩
      have visited : step (initialState input) ∈ executionStates input :=
        xgcdStep_run_initial_mem_executionStates input 0 (Euclid.gcdFuel_pos _)
          (by change (1 : Nat) ≠ 0; decide)
      have bounded := xgcdExecutionState_coefficientMagnitude_le_bound input visited
      have observed := (State.firstLeftCoefficient_natAbs_le_coefficientMagnitude
        (step (initialState input))).trans bounded
      have exactCoefficient : (step (initialState input)).firstLeftCoefficient =
          -((2 ^ (width + 1) - 1 : Nat) : Int) := by
        change 0 - (((2 ^ (width + 1) - 1) / 1 : Nat) : Int) * 1 = _
        rw [Nat.div_one, mul_one, zero_sub]
      rw [exactCoefficient, Int.natAbs_neg, Int.natAbs_natCast] at observed
      exact observed

/-- The original finite maximum is attained in the original trajectory at the endpoint word. -/
lemma executionCoefficientBound_eq (width : Nat) :
    executionCoefficientBound width = max 1 (2 ^ width - 1) :=
  le_antisymm (executionCoefficientBound_upper width)
    (max_le (one_le_executionCoefficientBound width)
      (maximalWord_le_executionCoefficientBound width))

/-- No replacement of the actual native width is needed to express it by ordinary arithmetic. -/
lemma executionCoefficientWidth_eq (width : Nat) :
    executionCoefficientWidth width = max 1 width + 2 := by
  have selectedSize := Nat.size_le_size (selectedBound_le_executionBound width)
  unfold executionCoefficientWidth coefficientWidth
  rw [max_eq_right (Nat.add_le_add_right selectedSize _)]
  congr 1
  cases width with
  | zero => simp [executionCoefficientBound_eq]
  | succ width =>
      have positive : 0 < (2 : Nat) ^ width := by positivity
      have capacity : 1 < (2 : Nat) ^ (width + 1) := by rw [pow_succ]; omega
      rw [executionCoefficientBound_eq, max_eq_right (by omega : 1 ≤ 2 ^ (width + 1) - 1),
        max_eq_right (Nat.succ_le_succ (Nat.zero_le width))]
      apply Nat.le_antisymm
      · exact Nat.size_le.mpr (by omega)
      · apply Nat.succ_le_of_lt
        apply Nat.lt_size.mpr
        rw [pow_succ]
        omega

end QuantumAlg.ClassicalAlgorithms.NumberTheory.XGCD
