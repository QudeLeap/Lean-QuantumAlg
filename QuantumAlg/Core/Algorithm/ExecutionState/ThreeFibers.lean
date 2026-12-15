/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ExecutionState

/-! # Complete three-fiber recorded operator sandwiches of an actual mixed state

The original finite carrier, its dictionary and its quantum register come
from the actual state. Both complete outcome domains, every retained label
and the full matrix sandwich remain in the returned data.
-/

namespace QuantumAlg.ExecutionState

open scoped BigOperators
noncomputable section

/-- Complete original/first/second fibers of the actual state's operator sandwiches. -/
@[expose]
public def recordedThreeSandwichBlocks
    {Original FirstOutcome SecondOutcome Label : Type}
    [Fintype Original] [Fintype FirstOutcome] [Fintype SecondOutcome] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → FirstOutcome → SecondOutcome → Label)
    (operator : Original → FirstOutcome → SecondOutcome → HilbertOperator R) :
    Label → HilbertOperator R :=
  fun returned => ∑ original, ∑ firstOutcome, ∑ secondOutcome,
    @ite (HilbertOperator R) (record original firstOutcome secondOutcome = returned)
      (Classical.propDecidable (record original firstOutcome secondOutcome = returned))
      (operator original firstOutcome secondOutcome * (state.block original).matrix *
        Matrix.conjTranspose (operator original firstOutcome secondOutcome)) 0

/-- The data expand to all three original finite sums and the complete sandwich. -/
public lemma recordedThreeSandwichBlocks_apply
    {Original FirstOutcome SecondOutcome Label : Type}
    [Fintype Original] [Fintype FirstOutcome] [Fintype SecondOutcome] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → FirstOutcome → SecondOutcome → Label)
    (operator : Original → FirstOutcome → SecondOutcome → HilbertOperator R) (returned : Label) :
    recordedThreeSandwichBlocks state record operator returned =
      ∑ original, ∑ firstOutcome, ∑ secondOutcome,
        @ite (HilbertOperator R) (record original firstOutcome secondOutcome = returned)
          (Classical.propDecidable (record original firstOutcome secondOutcome = returned))
          (operator original firstOutcome secondOutcome * (state.block original).matrix *
            Matrix.conjTranspose (operator original firstOutcome secondOutcome)) 0 := rfl

/-- Pointwise equal actual record/operator families retain exactly the same three-fiber data. -/
public lemma recordedThreeSandwichBlocks_congr
    {Original FirstOutcome SecondOutcome Label : Type}
    [Fintype Original] [Fintype FirstOutcome] [Fintype SecondOutcome] {R : Register}
    (state : ExecutionState Original R)
    (firstRecord secondRecord : Original → FirstOutcome → SecondOutcome → Label)
    (firstOperator secondOperator :
      Original → FirstOutcome → SecondOutcome → HilbertOperator R)
    (recordEq : ∀ original firstOutcome secondOutcome,
      firstRecord original firstOutcome secondOutcome =
        secondRecord original firstOutcome secondOutcome)
    (operatorEq : ∀ original firstOutcome secondOutcome,
      firstOperator original firstOutcome secondOutcome =
        secondOperator original firstOutcome secondOutcome)
    (returned : Label) :
    recordedThreeSandwichBlocks state firstRecord firstOperator returned =
      recordedThreeSandwichBlocks state secondRecord secondOperator returned := by
  have sameRecords : firstRecord = secondRecord :=
    funext fun original => funext fun firstOutcome => funext fun secondOutcome =>
      recordEq original firstOutcome secondOutcome
  have sameOperators : firstOperator = secondOperator :=
    funext fun original => funext fun firstOutcome => funext fun secondOutcome =>
      operatorEq original firstOutcome secondOutcome
  cases sameRecords
  cases sameOperators
  rfl

end
end QuantumAlg.ExecutionState
