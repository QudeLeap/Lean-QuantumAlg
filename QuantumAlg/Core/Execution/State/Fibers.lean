/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.ExecutionState

/-! # Complete matrix sandwich fibers of a retained four-part record

The original finite carrier and its dictionary come from the actual mixed
state. All four finite sums, every retained label and the complete operator
sandwich remain in the returned data. No correctness premise is introduced.
-/

namespace QuantumAlg.ExecutionState

open scoped BigOperators
noncomputable section

/-- Complete four-part retained-record fibers of the actual state's operator sandwiches. -/
@[expose]
public def recordedFourSandwichBlocks
    {Original Paths Reset Clear Label : Type}
    [Fintype Original] [Fintype Paths] [Fintype Reset] [Fintype Clear] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → Paths → Reset → Clear → Label)
    (operator : Original → Paths → Reset → Clear → HilbertOperator R) :
    Label → HilbertOperator R :=
  fun returned => ∑ original, ∑ paths, ∑ resetPath, ∑ clearPath,
    @ite (HilbertOperator R) (record original paths resetPath clearPath = returned)
      (Classical.propDecidable (record original paths resetPath clearPath = returned))
      (operator original paths resetPath clearPath * (state.block original).matrix *
        Matrix.conjTranspose (operator original paths resetPath clearPath)) 0

/-- The data retain all four complete fibers and exactly the original-state sandwich. -/
public lemma recordedFourSandwichBlocks_apply
    {Original Paths Reset Clear Label : Type}
    [Fintype Original] [Fintype Paths] [Fintype Reset] [Fintype Clear] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → Paths → Reset → Clear → Label)
    (operator : Original → Paths → Reset → Clear → HilbertOperator R) (returned : Label) :
    recordedFourSandwichBlocks state record operator returned =
      ∑ original, ∑ paths, ∑ resetPath, ∑ clearPath,
        @ite (HilbertOperator R) (record original paths resetPath clearPath = returned)
          (Classical.propDecidable (record original paths resetPath clearPath = returned))
          (operator original paths resetPath clearPath * (state.block original).matrix *
            Matrix.conjTranspose (operator original paths resetPath clearPath)) 0 := rfl

end
end QuantumAlg.ExecutionState
