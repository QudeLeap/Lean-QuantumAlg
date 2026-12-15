/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Record
import all QuantumAlg.Core.Execution.Instrument.Remap

/-! # A lexical scope release accumulates every original same-record coherent matrix -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

noncomputable section

private lemma scope_recorded_matrix
    {Original Outcome Middle Result : Type}
    [Fintype Original] [Fintype Outcome] [Fintype Middle] [Fintype Result]
    [DecidableEq Middle] [DecidableEq Result] {R S : Register}
    (same : R = S) (state : ExecutionState Middle R) (returned : ExecutionState Result S)
    (update : Middle → Result) (record : Original → Outcome → Middle)
    (branch : Original → Outcome → HilbertOperator R)
    (blocks : ∀ prior, (state.block prior).matrix = ∑ original, ∑ outcome,
      if record original outcome = prior then branch original outcome else 0)
    (actual : returned = (castScopeRegister same state).mapClassical update) (result : Result) :
    (returned.block result).matrix = ∑ original, ∑ outcome,
      if update (record original outcome) = result then
        cast (congrArg HilbertOperator same) (branch original outcome)
      else 0 := by
  cases same
  rw [actual]
  exact Instrument.mapClassical_retained_matrix state record branch blocks update result

private lemma scope_cast_branch_operator
    {R S : Register} (same : R = S) (operator input : HilbertOperator R) :
    cast (congrArg HilbertOperator same) (operator * input * operator.conjTranspose) =
      let current := cast (congrArg HilbertOperator same) operator
      current * cast (congrArg HilbertOperator same) input * current.conjTranspose := by
  cases same
  rfl

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
