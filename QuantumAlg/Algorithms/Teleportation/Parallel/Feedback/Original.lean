/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Matrix.Original
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete original correction records from fixed parallel feedback

The path comparison is the bijection of all actual paths, not a projection
to the selected bits. The full execution-state equality retains each actual
Store, hidden state, incoming history and arbitrary quantum reference, with
the exact original matrix on each block and no normalization or marginal.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The original correction selects one operator from each complete input Store. -/
private def originalCorrection (count : Nat) (environment : Parallel.model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (Parallel.model.HiddenState × History)) :
    State (Parallel.context count) Reference
      (Parallel.model.HiddenState × (History × OriginalCorrectionPath count)) :=
  (state.applyUnitary fun entry => UnitaryOperator.prodTensor
    ((selectedCorrection count (entry.1.read (resultInput count))).matrix environment.quantum)
    (1 : UnitaryOperator Reference)).mapClassical
      (fun entry => (entry.1, (entry.2.1, (entry.2.2, ⟨entry.1.read (resultInput count), ()⟩))))

/-- Relabeling the complete actual paths gives precisely the original correction execution. -/
lemma code_execute_originalBranch (count : Nat) (environment : Parallel.model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (Parallel.model.HiddenState × History)) :
    ((code count .empty .empty .empty).execute environment Reference state).mapHistory
        (fun record => (record.1, (record.2.1, originalPathEquiv count record.2.2))) =
      originalCorrection count environment Reference state := by
  rw [code_execute_selected, State.mapHistory]
  refine (ExecutionState.executionState_mapClassical_comp_instances
    (R := Register.prod (Parallel.context count).register Reference)
    (result := Classical.decEq _) _ _ _).trans ?_
  unfold originalCorrection
  apply Tree.selected_map_congr state
  · funext entry
    exact congrArg (fun operator : UnitaryOperator (Parallel.context count).register =>
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
        (selectedOperator_eq_original count environment.quantum entry.1)
  · funext entry
    exact congrArg (fun path : OriginalCorrectionPath count =>
      (entry.1, (entry.2.1, (entry.2.2, path))))
      (originalPathEquiv_selected count entry.1)

/-- Every full state block, including its subnormalized mass, survives the exact path relabeling. -/
lemma code_execute_originalBranch_block (count : Nat)
    (environment : Parallel.model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (Parallel.model.HiddenState × History))
    (record : Store (Parallel.context count) ×
      (Parallel.model.HiddenState × (History × OriginalCorrectionPath count))) :
    (((code count .empty .empty .empty).execute environment Reference state).mapHistory
        (fun history => (history.1, (history.2.1, originalPathEquiv count history.2.2)))).block
          record = (originalCorrection count environment Reference state).block record :=
  congrArg (fun output => output.block record)
    (code_execute_originalBranch count environment Reference state)

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
