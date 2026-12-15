/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Unitary
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Exact original-register operators through classical allocation

Each body supplies its actual store record, complete execution equation and
exact operator identity on stores that agree with the original caller reads.
The lexical allocator propagates all three through its actual pushes and pops.
The operator is selected before the body runs, on the initialized extended
store; release removes the cell from the actual returned store.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

private lemma register_eq_of_quantumWires {outer inner : RuntimeCtx .quantum}
    (same : outer.quantumWires = inner.quantumWires) : outer.register = inner.register :=
  congrArg
    (fun wires : List QuantumWire =>
      ({ Index := (index : Fin wires.length) → Fin (wires.get index).dimension
         fintype := inferInstance
         decEq := inferInstance } : Register))
    same

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {outer ctx : RuntimeCtx .quantum}

/-- Actual lexical scopes retain an exact operator identity on the original quantum register. -/
lemma withCellsWithQuantumWiresFrom_hasExactUnitaryRecord
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (originalOperator : Store outer → UnitaryOperator outer.register)
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    (bodyRecord : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      ∃ (record : Store inner →
          Store inner × (body cells distinct lift separated innerSame extension).Path)
        (actualOperator : Store inner → UnitaryOperator inner.register),
        (∀ (Reference : Register) {History : Type} [Fintype History]
          (state : State inner Reference (services.HiddenState × History)),
          (body cells distinct lift separated innerSame extension).execute
              environment Reference state =
            (state.applyUnitary fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
              (1 : UnitaryOperator Reference)).mapClassical fun entry =>
                let result := record entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) ∧
        (∀ (caller : Store outer) (store : Store inner),
          lift.ReadsAs caller store → lift.ReadsAs caller (record store).1) ∧
        (∀ (caller : Store outer) (store : Store inner),
          lift.ReadsAs caller store → actualOperator store =
            cast (congrArg UnitaryOperator (register_eq_of_quantumWires innerSame))
              (originalOperator caller))) :
    ∃ (record : Store ctx →
        Store ctx × (withCellsWithQuantumWiresFrom
          (model := .quantum gates oracles operations services) transport same shapes body).Path)
      (actualOperator : Store ctx → UnitaryOperator ctx.register),
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (withCellsWithQuantumWiresFrom
          (model := .quantum gates oracles operations services) transport same shapes body).execute
            environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              let result := record entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2)))) ∧
      (∀ (caller : Store outer) (store : Store ctx),
        transport.ReadsAs caller store → transport.ReadsAs caller (record store).1) ∧
      (∀ (caller : Store outer) (store : Store ctx),
        transport.ReadsAs caller store → actualOperator store =
          cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
            (originalOperator caller)) := by
  apply withCellsWithQuantumWiresFrom_property
    (model := .quantum gates oracles operations services) transport same shapes body
    (fun {inner} lift innerSame code => ∃ (record : Store inner → Store inner × code.Path)
      (actualOperator : Store inner → UnitaryOperator inner.register),
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State inner Reference (services.HiddenState × History)),
        code.execute environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              let result := record entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2)))) ∧
      (∀ (caller : Store outer) (store : Store inner),
        lift.ReadsAs caller store → lift.ReadsAs caller (record store).1) ∧
      (∀ (caller : Store outer) (store : Store inner),
        lift.ReadsAs caller store → actualOperator store =
          cast (congrArg UnitaryOperator (register_eq_of_quantumWires innerSame))
            (originalOperator caller)))
  · intro inner lift _ key shape fresh code available
    obtain ⟨record, actualOperator, equation, preserves, agrees⟩ := available
    refine ⟨Circuit.workspaceStoreRecord (model := .quantum gates oracles operations services)
      key shape fresh code record,
      (fun store => actualOperator (store.pushWorkspace key shape fresh)), ?_, ?_, ?_⟩
    · exact Circuit.execute_workspaceStoreUnitaryRecord environment key shape fresh
        code record actualOperator equation
    · intro caller store reads
      exact lift.workspaceTransport_readsAs_popWorkspace key shape fresh
        (preserves caller (store.pushWorkspace key shape fresh)
          (lift.workspaceTransport_readsAs_pushWorkspace key shape fresh reads))
    · intro caller store reads
      exact agrees caller (store.pushWorkspace key shape fresh)
        (lift.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
  · exact bodyRecord

end

end QuantumAlg.Execution.ClassicalWorkspace
