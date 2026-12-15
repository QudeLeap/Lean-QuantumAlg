/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.State.History.Sum

/-! # Observe a preserved execution after a real Boolean partition -/

namespace QuantumAlg.Execution

noncomputable section

open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {pre post : RuntimeCtx kind} {Reference : Register}
  {Hidden History Yes No : Type} [Fintype Hidden] [Fintype History] [Fintype Yes] [Fintype No]

private abbrev InputState := State pre Reference (Hidden × History)

private abbrev erasePath {Path : Type} (label : Hidden × (History × Path)) :
    Hidden × (History × Unit) := (label.1, (label.2.1, ()))

private def taggedPart
    (yes : Preserving Hidden pre post Reference Yes) (no : Preserving Hidden pre post Reference No)
    (choice : Bool) (state : InputState (pre := pre) (Reference := Reference) (Hidden := Hidden)
      (History := History)) : State post Reference (Hidden × (History × (Yes ⊕ No))) :=
  match choice with
  | true => ((yes state).val).mapHistory (fun entry => (entry.1, (entry.2.1, Sum.inl entry.2.2)))
  | false => ((no state).val).mapHistory (fun entry => (entry.1, (entry.2.1, Sum.inr entry.2.2)))

private lemma taggedPart_mass
    (yes : Preserving Hidden pre post Reference Yes) (no : Preserving Hidden pre post Reference No)
    (choice : Bool) (state : InputState (pre := pre) (Reference := Reference) (Hidden := Hidden)
      (History := History)) : (taggedPart yes no choice state).mass = state.mass := by
  cases choice with
  | false =>
    let tag (entry : Hidden × (History × No)) : Hidden × (History × (Yes ⊕ No)) :=
      (entry.1, (entry.2.1, Sum.inr entry.2.2))
    exact (State.mapHistory_mass (no state).val tag).trans (no state).property
  | true =>
    let tag (entry : Hidden × (History × Yes)) : Hidden × (History × (Yes ⊕ No)) :=
      (entry.1, (entry.2.1, Sum.inl entry.2.2))
    exact (State.mapHistory_mass (yes state).val tag).trans (yes state).property

private lemma taggedPart_mapHistory
    (yes : Preserving Hidden pre post Reference Yes) (no : Preserving Hidden pre post Reference No)
    (choice : Bool) (state : InputState (pre := pre) (Reference := Reference) (Hidden := Hidden)
      (History := History)) :
    (taggedPart yes no choice state).mapHistory erasePath =
      if choice then ((yes state).val).mapHistory erasePath else
        ((no state).val).mapHistory erasePath := by
  cases choice with
  | false =>
    simp only [taggedPart, State.mapHistory_comp, Bool.false_eq_true, ite_false]
    rfl
  | true =>
    simp only [taggedPart, State.mapHistory_comp, ite_true]
    rfl

/-- Erase only the selected arm's final label and retain all original state blocks. -/
lemma conditionalPreserving_keptBlock (read : Store pre → Bool)
    (yes : Preserving Hidden pre post Reference Yes) (no : Preserving Hidden pre post Reference No)
    (state : InputState (pre := pre) (Reference := Reference) (Hidden := Hidden) (History :=
      History))
    (result : Store post × (Hidden × (History × Unit))) :
    (((conditionalPreserving read yes no state).val.mapHistory erasePath).block result).matrix =
      ∑ choice : Bool,
        ((if choice then (((yes (state.selectClassical (fun entry => read entry.1)
          choice)).val).mapHistory erasePath)
          else (((no (state.selectClassical (fun entry => read entry.1) choice)).val).mapHistory
            erasePath)).block result).matrix := by
  let readLabel (entry : Store pre × (Hidden × History)) := read entry.1
  let selected (choice : Bool) := state.selectClassical readLabel choice
  let parts (choice : Bool) := taggedPart yes no choice (selected choice)
  have mass (choice : Bool) : (parts choice).mass = (selected choice).mass :=
    taggedPart_mass yes no choice (selected choice)
  have sameMass : (∑ choice, (parts choice).mass) = ∑ choice, (selected choice).mass :=
    Finset.sum_congr rfl (fun choice _ => mass choice)
  have partitionMass : (∑ choice, (selected choice).mass) = state.mass :=
    ExecutionState.sum_selectClassical_mass state readLabel
  have total : ∑ choice, (parts choice).mass ≤ 1 :=
    (sameMass.trans partitionMass).le.trans state.mass_le_one
  have actual : (conditionalPreserving read yes no state).val =
    ExecutionState.finiteSum parts total := rfl
  have expanded := congrArg (fun current : State post Reference (Hidden × (History × (Yes ⊕ No))) =>
    current.mapHistory erasePath) actual
  rw [expanded, State.mapHistory_finiteSum, ExecutionState.finiteSum_block_matrix]
  apply Finset.sum_congr rfl
  intro choice _
  exact congrArg (fun output => (output.block result).matrix)
    (taggedPart_mapHistory yes no choice (selected choice))

end

end QuantumAlg.Execution
