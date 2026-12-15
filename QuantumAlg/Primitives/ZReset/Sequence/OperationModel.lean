/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Primitives.ZReset.Sequence
import all QuantumAlg.Primitives.ZReset.Circuit.OperationModel
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.State.History

/-!
# Classical-language independence of a physical reset sequence

An additional classical operation grant does not alter the result of the
actual measurement-and-correction sequence. Only its mathematical path type
can vary with the selected model; the complete final store, persistent service
state and quantum-reference blocks agree after erasing that path.
-/

namespace QuantumAlg.ZReset

open Execution

noncomputable section

attribute [local implicit_reducible] sequence

variable {services : ClassicalOracleModel}

variable {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
  {environment : (ExecutionModel.quantum gates oracles .empty services).Environment}
  (implementations : ∀ wire,
    QuditShift.Realizations gates oracles ctx.quantumLayout wire)

/-- Erase only the two new child paths after the same actual sequential execution. -/
private lemma erase_execute_seq {model : ExecutionModel} {allowAllocation : Bool}
    {ctx : RuntimeCtx model.kind} (first second : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    ((first.seq second).execute environment Reference state).mapHistory
      (fun record => (record.1, record.2.1)) =
    (second.execute environment Reference (first.execute environment Reference state)).mapHistory
      (fun record => (record.1, record.2.1.1)) := by
  simp only [Circuit.execute_seq, State.mapHistory_comp, Function.comp_def]

/-- The interpreter ignores a preceding child's new path when the final result erases it. -/
private lemma erase_execute_seq_comp {model : ExecutionModel} {allowAllocation : Bool}
    {ctx : RuntimeCtx model.kind} (first second : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    ((first.seq second).execute environment Reference state).mapHistory
      (fun record => (record.1, record.2.1)) =
    (second.execute environment Reference
      ((first.execute environment Reference state).mapHistory
        (fun record => (record.1, record.2.1)))).mapHistory
      (fun record => (record.1, record.2.1)) := by
  have natural := Circuit.execute_mapHistory (model := model) second environment Reference
    (first.execute environment Reference state) (fun history : History × first.Path => history.1)
  have erased := congrArg
    (fun result : State ctx Reference (model.HiddenState × (History × second.Path)) =>
      result.mapHistory (fun record => (record.1, record.2.1))) natural
  simp only [State.mapHistory_comp, Function.comp_def] at erased
  exact (erase_execute_seq first second environment Reference state).trans erased.symm

/-- Changing only the classical operation grant preserves the complete output
state after dropping the reset path record. -/
lemma sequence_execute_operationModel {allowAllocation : Bool} (readouts : List (ZReadout ctx))
    (operations : ClassicalOpModel) {Reference : Register} {History : Type}
    [Fintype History]
    (state : State ctx Reference
      ((ExecutionModel.quantum gates oracles .empty services).HiddenState × History)) :
    ((sequence (allowAllocation := allowAllocation) (services := services) implementations readouts
        operations).execute
      ⟨environment.quantum, environment.classical⟩ Reference
      state).mapHistory
      (fun record => (record.1, record.2.1)) =
    ((sequence (allowAllocation := allowAllocation) (services := services) implementations
        readouts).execute
      ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
      (fun record => (record.1, record.2.1)) := by
  induction readouts generalizing History with
  | nil => rfl
  | cons head tail ih =>
      let first := circuit (allowAllocation := allowAllocation) (services := services)
        head.wire head.output (implementations head.wire) operations
      let original := circuit (allowAllocation := allowAllocation) (services := services)
        head.wire head.output (implementations head.wire)
      let rest := sequence (allowAllocation := allowAllocation) (services := services)
        implementations tail operations
      let originalRest := sequence (allowAllocation := allowAllocation) (services := services)
        implementations tail
      change ((first.seq rest).execute
        ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
          (fun record => (record.1, record.2.1)) =
        ((original.seq originalRest).execute
          ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
          (fun record => (record.1, record.2.1))
      have headEq := circuit_execute_operationModel_erased
        (allowAllocation := allowAllocation) (environment := environment)
        head.wire head.output (implementations head.wire) operations state
      have middleEq := congrArg
        (fun before : State ctx Reference (services.HiddenState × History) =>
          (rest.execute ⟨environment.quantum, environment.classical⟩ Reference before).mapHistory
            (fun record => (record.1, record.2.1))) headEq
      have tailEq := ih ((original.execute
        ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
          (fun record => (record.1, record.2.1)))
      exact (erase_execute_seq_comp first rest
        ⟨environment.quantum, environment.classical⟩ Reference state).trans
        (middleEq.trans (tailEq.trans
          (erase_execute_seq_comp original originalRest
            ⟨environment.quantum, environment.classical⟩ Reference state).symm))

end

end QuantumAlg.ZReset
