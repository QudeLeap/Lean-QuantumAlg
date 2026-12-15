/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Remap

/-! # Sequential complete matrix blocks with the actual returned record -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma fed_composed_blocks {Original Middle Returned First Last : Type}
    [Fintype Original] [Fintype Middle] [Fintype Returned] [Fintype First] [Fintype Last]
    {R : Register} (input : ExecutionState Original R) (middle : ExecutionState Middle R)
    (output : ExecutionState Returned R) (firstRecord : Original → First → Middle)
    (lastRecord : Middle → Last → Returned)
    (firstOperator : Original → First → HilbertOperator R)
    (lastOperator : Middle → Last → HilbertOperator R)
    (firstBlocks : ∀ result, (middle.block result).matrix =
      ∑ original, ∑ first, if firstRecord original first = result then
        firstOperator original first * (input.block original).matrix *
          (firstOperator original first).conjTranspose else 0)
    (lastBlocks : ∀ result, (output.block result).matrix =
      ∑ prior, ∑ last, if lastRecord prior last = result then
        lastOperator prior last * (middle.block prior).matrix *
          (lastOperator prior last).conjTranspose else 0)
    (result : Returned) :
    (output.block result).matrix =
      ∑ original, ∑ first, ∑ last,
        if lastRecord (firstRecord original first) last = result then
          (lastOperator (firstRecord original first) last * firstOperator original first) *
            (input.block original).matrix *
              (lastOperator (firstRecord original first) last *
                firstOperator original first).conjTranspose else 0 := by
  rw [lastBlocks]
  simp_rw [firstBlocks]
  simpa only [Matrix.conjTranspose_mul, mul_assoc] using
    Instrument.composeRetainedBlocks firstRecord lastRecord
      (fun original first => firstOperator original first * (input.block original).matrix *
        (firstOperator original first).conjTranspose) lastOperator result

end

end QuantumAlg.Execution
