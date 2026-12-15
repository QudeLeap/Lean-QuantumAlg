/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Circuit.Effect
import all QuantumAlg.Core.Execution.State.Support

/-! # Compose indistinguishable stored outputs over every actual chronological occurrence -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
  {firstAllocation secondAllocation : Bool}
  (environment : model.Environment)

/-- Forget the path of an unchanged child while keeping its full output and incoming history. -/
lemma SameOutcomes.reflStore {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post firstAllocation) :
    SameOutcomes environment (left := code) (right := code) (fun _ => ()) (fun _ => ()) := by
  intro Reference History _ state
  rfl

/-- Keep all prior labels when substituting indistinguishable children of an actual sequence. -/
lemma SameOutcomes.seqStore {pre middle post : RuntimeCtx model.kind}
    {first : Circuit model pre middle firstAllocation} {second : Circuit model middle post
      firstAllocation}
    {original : Circuit model pre middle secondAllocation}
    {tail : Circuit model middle post secondAllocation}
    (head : SameOutcomes environment (left := first) (right := original) (fun _ => ()) (fun _ =>
      ()))
    (rest : SameOutcomes environment (left := second) (right := tail) (fun _ => ()) (fun _ => ())) :
    SameOutcomes environment (left := first.seq second) (right := original.seq tail)
      (fun _ => ()) (fun _ => ()) :=
  SameOutcomes.map environment (SameOutcomes.seq environment head rest) (fun _ => ())

/-- Chronological occurrences carry the complete joint state from the previous occurrence. -/
lemma forRange_sameStore (count : Nat)
    (first : Fin count → Circuit model ctx ctx firstAllocation)
    (second : Fin count → Circuit model ctx ctx secondAllocation)
    (same : ∀ index, SameOutcomes environment (left := first index) (right := second index)
      (fun _ => ()) (fun _ => ())) :
    SameOutcomes environment (left := forRange count first) (right := forRange count second)
      (fun _ => ()) (fun _ => ()) := by
  induction count with
  | zero =>
      intro Reference History _ state
      rfl
  | succ prior ih =>
      have tail := ih (fun index => first index.succ) (fun index => second index.succ)
        (fun index => same index.succ)
      exact SameOutcomes.seqStore environment (same 0) tail

/-- A stored success effect can use the exact joint-state comparison without dropping Reference. -/
lemma SameOutcomes.effectWeight_store {origin final : RuntimeCtx model.kind}
    {first : Circuit model origin final firstAllocation}
    {second : Circuit model origin final secondAllocation}
    (same : SameOutcomes environment (left := first) (right := second) (fun _ => ()) (fun _ => ()))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State origin Reference (model.HiddenState × History))
    (effect : Store final → History → Effect (final.register.prod Reference)) :
    ((first.execute environment Reference state).effectWeight
      (fun entry => effect entry.1 entry.2.2.1)) =
      ((second.execute environment Reference state).effectWeight
        (fun entry => effect entry.1 entry.2.2.1)) := by
  have equal := congrArg (fun output : State final Reference (model.HiddenState ×
    (History × Unit)) =>
    output.effectWeight (fun entry => effect entry.1 entry.2.2.1)) (same Reference state)
  simpa only [State.effectWeight_mapHistory] using equal

private lemma live_history {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (project : H → K) (entry : Store ctx × H)
    (live : 0 < (state.block entry).mass) :
    0 < ((state.mapHistory project).block (entry.1, project entry.2)).mass := by
  classical
  rw [State.mapHistory, ExecutionState.mapClassical_block_mass_pos_iff]
  exact ⟨entry, rfl, live⟩

/-- Equal observations transfer any property of every positively supported output Store. -/
lemma SameOutcomes.storeSupport {origin final : RuntimeCtx model.kind}
    {first : Circuit model origin final firstAllocation}
    {second : Circuit model origin final secondAllocation}
    {Outcome : Type} [Fintype Outcome]
    {left : first.Path → Outcome} {right : second.Path → Outcome}
    (same : SameOutcomes environment (left := first) (right := second) left right)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State origin Reference (model.HiddenState × History))
    (property : Store final → Prop)
    (support : ∀ entry, 0 < ((second.execute environment Reference state).block entry).mass →
      property entry.1) :
    ∀ entry, 0 < ((first.execute environment Reference state).block entry).mass →
      property entry.1 := by
  intro entry live
  let record := (entry.1, (entry.2.1, (entry.2.2.1, left entry.2.2.2)))
  have observed : 0 < (((first.execute environment Reference state).mapHistory fun value =>
      (value.1, (value.2.1, left value.2.2))).block record).mass := by
    exact live_history (first.execute environment Reference state)
      (fun value => (value.1, (value.2.1, left value.2.2))) entry live
  rw [same Reference state] at observed
  exact State.supported_store_mapHistory (second.execute environment Reference state)
    (fun value => (value.1, (value.2.1, right value.2.2))) property support record observed

end

end QuantumAlg.Circuit
