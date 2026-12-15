/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Switch

/-! # A stored bit fixed on all positive input blocks selects a single execution arm -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma execute_ifBit_fixed {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (input : CInputRef pre .bit) (whenTrue whenFalse : Circuit model pre post)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History)) (value : Bool)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toBool = value) :
    (Circuit.ifBit input whenTrue whenFalse).execute environment Reference state =
      match value with
      | true => (whenTrue.execute environment Reference state).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
      | false => (whenFalse.execute environment Reference state).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inr history.2.2))) := by
  have selected (choice : Bool) := switch_select_of_fixed state
    (fun entry => (entry.1.read input).toBool) value choice fixed
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  change (∑ choice : Bool,
    ((match choice with
      | true => (whenTrue.execute environment Reference
          (state.selectClassical (fun entry => (entry.1.read input).toBool) choice)).mapHistory
            (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
      | false => (whenFalse.execute environment Reference
          (state.selectClassical (fun entry => (entry.1.read input).toBool) choice)).mapHistory
            (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))).block
      result).matrix) = _
  simp only [selected, Fintype.sum_bool]
  cases value <;>
    simp [switch_execute_zero, switch_mapHistory_zero, ExecutionState.zero_block,
      DensityOperator.zero_matrix]

end

end QuantumAlg.Circuit
