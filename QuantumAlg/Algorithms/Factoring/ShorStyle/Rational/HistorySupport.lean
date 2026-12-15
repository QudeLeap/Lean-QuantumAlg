/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.AttemptSupport
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Support
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Probability

/-! # A later actual program cannot turn an impossible earlier path into a supported one -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma execute_preserves_history_support {model : ExecutionModel}
    {ctx post : RuntimeCtx model.kind} (code : Circuit model ctx post)
    (env : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (normalized : state.IsNormalized)
    (property : History → Prop)
    (all : ∀ entry, 0 < (state.block entry).mass → property entry.2.2)
    (entry : Store post × (model.HiddenState × (History × code.Path)))
    (positive : 0 < ((code.execute env Reference state).block entry).mass) :
    property entry.2.2.1 := by
  classical
  let distribution := state.toPMF normalized
  obtain ⟨witness, supported⟩ := distribution.support_nonempty
  have witnessPositive := (ExecutionState.mem_support_toPMF_iff state normalized witness).mp
    supported
  have witnessProperty := all witness witnessPositive
  let qualify (history : History) := if property history then history else witness.2.2
  have qualified (history : History) : property (qualify history) := by
    by_cases good : property history
    · simpa only [qualify, ite_eq_left good] using good
    · simpa only [qualify, ite_eq_right good] using witnessProperty
  let update (label : Store ctx × (model.HiddenState × History)) :=
    (label.1, (label.2.1, qualify label.2.2))
  have same : state.mapClassical update = state := by
    refine (ExecutionState.mapClassical_congr_on_positive state update id ?_).trans
      (ExecutionState.mapClassical_id state)
    intro label present
    have fixed := all label present
    change (label.1, (label.2.1, qualify label.2.2)) = label
    rw [show qualify label.2.2 = label.2.2 from ite_eq_left fixed]
  have preserves : state.mapHistory (fun label => (label.1, qualify label.2)) = state :=
    (ExecutionState.executionState_mapClassical_congr state rfl).trans same
  let after := code.execute env Reference state
  let retag (label : model.HiddenState × (History × code.Path)) :
      model.HiddenState × (History × code.Path) :=
    (label.1, (qualify label.2.1, label.2.2))
  have law : after = after.mapHistory retag := by
    have natural := Circuit.execute_mapHistory code env Reference state qualify
    rw [preserves] at natural
    exact natural
  have mapped : 0 < ((after.mapHistory retag).block entry).mass := by
    rw [← law]
    exact positive
  obtain ⟨source, equal, _⟩ := positive_history_source after retag entry mapped
  have path : qualify source.2.2.1 = entry.2.2.1 := congrArg (·.2.2.1) equal
  rw [← path]
  exact qualified _

end

end QuantumAlg.Factoring.ShorStyle.Rational
