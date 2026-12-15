/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Primitives.ZReset.Circuit
import all QuantumAlg.Components.QuditShift.Reset.Circuit
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.Classical.Composition

/-!
# Classical-language independence of one physical reset

The actual one-wire reset contains measurement, stored-result selection and a
native quantum correction. An additional classical operation model changes
only its mathematical path carrier. The explicit bijection below retains the
measurement value and the complete correction path separately. The execution
equation retains every Store, HiddenState, prior History and Reference block.
-/

namespace QuantumAlg.ZReset

open Execution

noncomputable section

variable {services : ClassicalOracleModel}

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- Retain both nominal finite values under a change of unused classical grant. -/
def operationModelPathEquiv {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) :
    (circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations).Path ≃
    (circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations operations).Path := by
  let input : CInputRef ctx (.finite (ctx.quantumLayout.wire wire).dimension) :=
    .storage output.toCStorageRef
  let first : Fin (ctx.quantumLayout.wire wire).dimension →
      Circuit (.quantum gates oracles .empty services) ctx ctx allowAllocation :=
    fun index => .unitary (realizations (-index)).circuit
  let second : Fin (ctx.quantumLayout.wire wire).dimension →
      Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
    fun index => .unitary (realizations (-index)).circuit
  change (Fin (ctx.quantumLayout.wire wire).dimension × (Circuit.switch input first).Path) ≃
    (Fin (ctx.quantumLayout.wire wire).dimension × (Circuit.switch input second).Path)
  exact Equiv.prodCongr (Equiv.refl _)
    ((Circuit.switchPathEquiv input first).trans (Circuit.switchPathEquiv input second).symm)

/-- The actual measured value and its actual complete correction path are retained. -/
lemma operationModelPathEquiv_record {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) (outcome : Fin (ctx.quantumLayout.wire wire).dimension) :
    operationModelPathEquiv (allowAllocation := allowAllocation) (services := services)
      wire output realizations operations
      (QuditShift.resetCircuitPath (allowAllocation := allowAllocation)
        wire output realizations outcome .empty services) =
      QuditShift.resetCircuitPath (allowAllocation := allowAllocation)
        wire output realizations outcome operations services := by
  let input : CInputRef ctx (.finite (ctx.quantumLayout.wire wire).dimension) :=
    .storage output.toCStorageRef
  let first : Fin (ctx.quantumLayout.wire wire).dimension →
      Circuit (.quantum gates oracles .empty services) ctx ctx allowAllocation :=
    fun index => .unitary (realizations (-index)).circuit
  let second : Fin (ctx.quantumLayout.wire wire).dimension →
      Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
    fun index => .unitary (realizations (-index)).circuit
  change (outcome, (Circuit.switchPathEquiv input second).symm
      ((Circuit.switchPathEquiv input first)
        ((Circuit.switchPathEquiv input first).symm ⟨outcome, ()⟩))) =
    (outcome, (Circuit.switchPathEquiv input second).symm ⟨outcome, ()⟩)
  rw [Equiv.apply_symm_apply]

/-- Record the actual output write, measurement, and entire stored correction path. -/
private def operationModelRecord {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) {History : Type}
    (entry : Store ctx × (services.HiddenState × History))
    (outcome : Fin (ctx.quantumLayout.wire wire).dimension) :
    Store ctx × (services.HiddenState ×
      (History × (circuit (allowAllocation := allowAllocation) (services := services)
        wire output realizations operations).Path)) :=
  (entry.1.write output (.finite outcome), (entry.2.1, (entry.2.2,
    QuditShift.resetCircuitPath (allowAllocation := allowAllocation)
      wire output realizations outcome operations services)))

/-- Derive the same measured native correction on every complete input block. -/
private lemma circuit_execute_operationModel_record {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel}
    {environment : (ExecutionModel.quantum gates oracles .empty services).Environment}
    {ctx : RuntimeCtx .quantum} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) {Reference : Register} {History : Type}
    [Fintype History] (state : State ctx Reference (services.HiddenState × History)) :
    (circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations operations).execute
      ⟨environment.quantum, environment.classical⟩ Reference state =
    ((ExecutionState.measureZ state
      (fun basis : (Register.prod ctx.register Reference).Index => basis.1 wire)).applyUnitary
        fun entry => UnitaryOperator.prodTensor
          (QuditShift.operator ctx.quantumLayout wire (-entry.2))
          (1 : UnitaryOperator Reference)).mapClassical
      (fun entry => operationModelRecord (allowAllocation := allowAllocation)
        (services := services) wire output realizations operations entry.1 entry.2) := by
  have sequential := Circuit.execute_seq
    (model := .quantum gates oracles operations services)
    (environment := ⟨environment.quantum, environment.classical⟩)
    (allowAllocation := allowAllocation)
    (Circuit.measureZ (allowAllocation := allowAllocation) (classicalOracles := services)
      (operations := operations) (gates := gates) (oracles := oracles) wire output)
    (Circuit.finiteSelectedUnitary (.storage output.toCStorageRef)
      (fun value => (realizations (-value)).circuit)) state
  refine sequential.trans ?_
  simp only [Circuit.execute_measureZ, Circuit.finiteSelectedUnitary_execute,
    ExecutionState.applyUnitary_mapClassical, Store.read_write_same,
    CShape.Value.toFin_finite, State.mapHistory,
    UnitaryCircuit.ExactRealization.matrix_eq,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def,
    operationModelRecord, QuditShift.resetCircuitPath]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- An unused classical grant preserves the complete state through the explicit path bijection. -/
lemma circuit_execute_operationModel {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel}
    {environment : (ExecutionModel.quantum gates oracles .empty services).Environment}
    {ctx : RuntimeCtx .quantum} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) {Reference : Register} {History : Type}
    [Fintype History]
    (state : State ctx Reference
      ((ExecutionModel.quantum gates oracles .empty services).HiddenState × History)) :
    (circuit (allowAllocation := allowAllocation) (services := services) wire output realizations
      operations).execute ⟨environment.quantum, environment.classical⟩ Reference state =
    ((circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations).execute
      ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
      (fun record => (record.1, (record.2.1,
        operationModelPathEquiv (allowAllocation := allowAllocation) (services := services)
          wire output realizations operations record.2.2))) := by
  rw [circuit_execute_operationModel_record (environment := environment),
    circuit_execute_operationModel_record (environment := environment)]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def, operationModelRecord]
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  rw [operationModelPathEquiv_record]

/-- Forget only this reset's new path while retaining every earlier history value. -/
lemma circuit_execute_operationModel_erased {allowAllocation : Bool}
    {gates : GateModel} {oracles : OracleModel}
    {environment : (ExecutionModel.quantum gates oracles .empty services).Environment}
    {ctx : RuntimeCtx .quantum} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel) {Reference : Register} {History : Type}
    [Fintype History] (state : State ctx Reference (services.HiddenState × History)) :
    ((circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations operations).execute
      ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
        (fun record => (record.1, record.2.1)) =
    ((circuit (allowAllocation := allowAllocation) (services := services)
      wire output realizations).execute
      ⟨environment.quantum, environment.classical⟩ Reference state).mapHistory
        (fun record => (record.1, record.2.1)) := by
  have complete := circuit_execute_operationModel (allowAllocation := allowAllocation)
    (environment := environment) wire output realizations operations state
  have erased := congrArg
    (fun result : State ctx Reference
      (services.HiddenState × (History ×
        (circuit (allowAllocation := allowAllocation) (services := services)
          wire output realizations operations).Path)) =>
      result.mapHistory (fun record => (record.1, record.2.1))) complete
  dsimp only [ExecutionModel.kind, ExecutionModel.HiddenState,
    ExecutionModel.classicalOracles, ExecutionModel.hiddenStateFintype] at erased ⊢
  simpa only [State.mapHistory_comp, Function.comp_def] using erased

end

end QuantumAlg.ZReset
