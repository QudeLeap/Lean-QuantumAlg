/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ExecutionState
public import QuantumAlg.Core.Execution.Instrument.Retained
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete retained blocks between actual unitary records

The middle transition has its proved full block equation. Classical updates
may overwrite earlier values; every original fiber and actual outcome remains
in the final sum. Both unitaries read the real chronological records. This is
finite matrix algebra and introduces no physical instruction or access grant.
-/

public section

namespace QuantumAlg.Execution.Instrument

noncomputable section

open scoped BigOperators

/-- Compose a recorded unitary prefix, a full retained transition and a recorded unitary tail. -/
lemma retained_unitary_sandwich_blocks
    {Original Before Outcome After Result : Type}
    [Fintype Original] [Fintype Before] [Fintype Outcome] [Fintype After] [Fintype Result]
    [DecidableEq Before] [DecidableEq After] [DecidableEq Result]
    {R : Register} (state : ExecutionState Original R)
    (beforeRecord : Original → Before) (beforeOperator : Original → UnitaryOperator R)
    (middle : ExecutionState Before R → ExecutionState After R)
    (middleRecord : Before → Outcome → After)
    (middleOperator : Before → Outcome → HilbertOperator R)
    (middleBlocks : ∀ input returned, ((middle input).block returned).matrix =
      ∑ original : Before, ∑ outcome : Outcome,
        if middleRecord original outcome = returned then
          middleOperator original outcome * (input.block original).matrix *
            (middleOperator original outcome).conjTranspose else 0)
    (afterRecord : After → Result) (afterOperator : After → UnitaryOperator R)
    (returned : Result) :
    ((((middle ((state.applyUnitary beforeOperator).mapClassical beforeRecord)).applyUnitary
      afterOperator).mapClassical afterRecord).block returned).matrix =
      ∑ original : Original, ∑ outcome : Outcome,
        if afterRecord (middleRecord (beforeRecord original) outcome) = returned then
          let branch :=
            (afterOperator (middleRecord (beforeRecord original) outcome) : HilbertOperator R) *
              middleOperator (beforeRecord original) outcome *
                (beforeOperator original : HilbertOperator R)
          branch * (state.block original).matrix * branch.conjTranspose
        else 0 := by
  let prepared := (state.applyUnitary beforeOperator).mapClassical beforeRecord
  let firstBlock := fun original : Original =>
    (beforeOperator original : HilbertOperator R) * (state.block original).matrix *
      (beforeOperator original : HilbertOperator R).conjTranspose
  have firstBlocks (selected : Before) :
      (prepared.block selected).matrix =
        ∑ original : Original, ∑ _ : Unit,
          if beforeRecord original = selected then firstBlock original else 0 := by
    simp only [Fintype.sum_unique]
    rfl
  have composedMiddle (selected : After) :
      ((middle prepared).block selected).matrix =
        ∑ original : Original, ∑ outcome : Outcome,
          if middleRecord (beforeRecord original) outcome = selected then
            middleOperator (beforeRecord original) outcome * firstBlock original *
              (middleOperator (beforeRecord original) outcome).conjTranspose else 0 := by
    rw [middleBlocks]
    simp_rw [firstBlocks]
    simpa only [Fintype.sum_unique] using
      (composeRetainedBlocks (fun original (_ : Unit) => beforeRecord original)
        middleRecord (fun original _ => firstBlock original) middleOperator selected)
  change (∑ selected : After, if afterRecord selected = returned then
    (afterOperator selected : HilbertOperator R) * ((middle prepared).block selected).matrix *
      (afterOperator selected : HilbertOperator R).conjTranspose else 0) = _
  simp_rw [composedMiddle]
  have composed := composeRetainedBlocks
    (fun original outcome => middleRecord (beforeRecord original) outcome)
    (fun selected (_ : Unit) => afterRecord selected)
    (fun original outcome => middleOperator (beforeRecord original) outcome *
      firstBlock original * (middleOperator (beforeRecord original) outcome).conjTranspose)
    (fun selected _ => (afterOperator selected : HilbertOperator R)) returned
  refine (show _ = _ from (by simpa only [Fintype.sum_unique] using composed)).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  by_cases selected : afterRecord (middleRecord (beforeRecord original) outcome) = returned
  · simp only [ite_eq_left selected, firstBlock, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp only [ite_eq_right selected]

end

end QuantumAlg.Execution.Instrument
