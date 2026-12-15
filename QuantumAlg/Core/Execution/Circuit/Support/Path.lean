/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path

/-! # Actual positive preceding and suffix paths in a joint execution block -/

namespace QuantumAlg.Circuit

open Execution
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} {allowAllocation : Bool} {Reference : Register}
  {pre middle post : RuntimeCtx model.kind} {History : Type} [Fintype History]

private lemma earlier_history_support (code : Circuit model middle post allowAllocation)
    (environment : model.Environment) {Label : Type}
    (incoming : State middle Reference (model.HiddenState × History))
    (read : History → Label)
    (updated : Store post × (model.HiddenState × (History × code.Path)))
    (positive : 0 < ((code.execute environment Reference incoming).block updated).mass) :
    ∃ source, 0 < (incoming.block source).mass ∧
      read source.2.2 = read updated.2.2.1 := by
  classical
  let selected := read updated.2.2.1
  let final := code.execute environment Reference incoming
  let fiber := final.selectHistory (fun history => read history.2.1) selected
  have retained : (fiber.block updated).mass = (final.block updated).mass := by
    change ((final.selectClassical (fun entry => read entry.2.2.1) selected).block
      updated).mass = _
    rw [ExecutionState.selectClassical_block, ite_eq_left (show _ = _ from rfl)]
  have active : 0 < fiber.mass := (retained.symm ▸ positive).trans_le
    (fiber.block_mass_le updated)
  change 0 < ((code.execute environment Reference incoming).selectHistory
    (fun history => read history.2.1) selected).mass at active
  rw [Circuit.execute_selectHistory code environment Reference incoming read selected,
    Circuit.execute_mass] at active
  let inputs := incoming.selectHistory (fun history => read history.2) selected
  change 0 < ∑ source, (inputs.block source).mass at active
  rw [Finset.sum_pos_iff_of_nonneg (fun source _ => (inputs.block source).mass_nonneg)] at active
  obtain ⟨source, _, sourcePositive⟩ := active
  change 0 < ((incoming.selectClassical (fun entry => read entry.2.2) selected).block
    source).mass at sourcePositive
  rw [ExecutionState.selectClassical_block] at sourcePositive
  by_cases same : read source.2.2 = selected
  · rw [ite_eq_left same] at sourcePositive
    exact ⟨source, sourcePositive, same⟩
  · rw [ite_eq_right same, DensityOperator.zero_mass] at sourcePositive
    exact False.elim ((lt_irrefl 0) sourcePositive)

private lemma source_of_mapped_history {kind : ProblemKind} {context : RuntimeCtx kind}
    {Before After : Type} [Fintype Before] [Fintype After]
    (incoming : State context Reference Before) (map : Before → After)
    (result : Store context × After)
    (positive : 0 < ((incoming.mapHistory map).block result).mass) :
    ∃ original, map original.2 = result.2 ∧ 0 < (incoming.block original).mass := by
  classical
  rw [State.mapHistory] at positive
  obtain ⟨original, same, active⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ result).mp positive
  exact ⟨original, congrArg Prod.snd same, active⟩

private def regroupHistory {A B : Type} (history : model.HiddenState × ((History × A) × B)) :
    model.HiddenState × (History × (A × B)) :=
  (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))

private lemma sequence_supported_tail (environment : model.Environment)
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (incoming : State pre Reference (model.HiddenState × History))
    (result : Store post × (model.HiddenState × (History × (first.seq second).Path)))
    (positive : 0 < (((first.seq second).execute environment Reference incoming).block
      result).mass) :
    let final := second.execute environment Reference (first.execute environment Reference incoming)
    ∃ updated, regroupHistory (model := model) (History := History) updated.2 = result.2 ∧
      0 < (final.block updated).mass := by
  let final := second.execute environment Reference (first.execute environment Reference incoming)
  have step := Circuit.execute_seq first second incoming (environment := environment)
    (Reference := Reference)
  exact source_of_mapped_history final (regroupHistory (model := model) (History := History)) result
    ((congrArg (fun state => 0 < (state.block result).mass) step).mp positive)

/-- A supported sequence path has its genuine supported preceding and suffix paths. -/
lemma seq_path_support (environment : model.Environment)
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (incoming : State pre Reference (model.HiddenState × History))
    (result : Store post × (model.HiddenState × (History × (first.seq second).Path)))
    (positive : 0 < (((first.seq second).execute environment Reference incoming).block
      result).mass) :
    (∃ preceding, 0 < ((first.execute environment Reference incoming).block preceding).mass ∧
      preceding.2.2.2 = result.2.2.2.1) ∧
    ∃ suffix, 0 < ((second.execute environment Reference
      (first.execute environment Reference incoming)).block suffix).mass ∧
      suffix.2.2.2 = result.2.2.2.2 := by
  classical
  let intermediate := first.execute environment Reference incoming
  obtain ⟨updated, same, updatedPositive⟩ :=
    sequence_supported_tail environment first second incoming result positive
  obtain ⟨before, beforePositive, previousPath⟩ :=
    earlier_history_support second environment intermediate Prod.snd updated updatedPositive
  have split : (updated.2.2.1.2, updated.2.2.2) = result.2.2.2 :=
    congrArg (fun entry => entry.2.2) same
  exact ⟨⟨before, beforePositive, previousPath.trans (congrArg Prod.fst split)⟩,
    ⟨updated, updatedPositive, congrArg Prod.snd split⟩⟩


section Range

variable {ctx : RuntimeCtx model.kind}

/-- Each real step inherits the invariant and contributes its supported duration. -/
lemma forRange_supported_quantumTime_le (environment : model.Environment)
    (invariant : ∀ {H : Type} [Fintype H], State ctx Reference (model.HiddenState × H) → Prop)
    (count : Nat) (body : Fin count → Circuit model ctx ctx allowAllocation) (bound : Nat)
    (preserve : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      invariant ((body index).execute environment Reference initial))
    (stepTime : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      ∀ output, 0 < (((body index).execute environment Reference initial).block output).mass →
        (body index).quantumTime output.2.2.2 ≤ bound)
    (incoming : State ctx Reference (model.HiddenState × History))
    (ready : invariant incoming)
    (result : Store ctx × (model.HiddenState × (History × (forRange count body).Path)))
    (positive : 0 < (((forRange count body).execute environment Reference incoming).block
      result).mass) :
    (forRange count body).quantumTime result.2.2.2 ≤ count * bound := by
  induction count generalizing History with
  | zero =>
      let code : Circuit model ctx ctx allowAllocation := .id ctx
      let selected : code.Path := result.2.2.2
      have zero := Circuit.quantumTime_id (model := model) (allowAllocation := allowAllocation)
        ctx selected
      exact zero.trans_le (Nat.zero_le _)
  | succ count earlier =>
      let head := body 0
      let tail := forRange count (fun i => body i.succ)
      obtain ⟨⟨first, firstPositive, firstPath⟩, second, secondPositive, secondPath⟩ :=
        seq_path_support environment head tail incoming result positive
      have firstBound := stepTime 0 incoming ready first firstPositive
      have secondBound := earlier (fun i => body i.succ) (fun i => preserve i.succ)
        (fun i => stepTime i.succ) (head.execute environment Reference incoming)
        (preserve 0 incoming ready) second secondPositive
      let selected : (head.seq tail).Path := result.2.2.2
      have time := Circuit.quantumTime_seq head tail selected.1 selected.2
      have left : head.quantumTime selected.1 ≤ bound := firstPath ▸ firstBound
      have right : tail.quantumTime selected.2 ≤ count * bound := secondPath ▸ secondBound
      exact time.trans_le ((Nat.add_le_add left right).trans_eq
        ((Nat.add_comm bound _).trans (Nat.succ_mul count bound).symm))

end Range

end

end QuantumAlg.Circuit
