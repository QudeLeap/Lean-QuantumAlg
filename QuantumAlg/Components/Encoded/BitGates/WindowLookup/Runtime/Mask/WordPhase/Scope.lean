/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Unitary
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord

/-! # Releasing classical cells after a specified caller update and physical operator -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {outer : RuntimeCtx .quantum}
  (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
  (update : Store outer → Store outer)
  (selected : Store outer → UnitaryOperator outer.register)

/-- The updated caller and physical matrix are determined by the original input store. -/
def Projects {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum gates oracles operations services) inner inner) : Prop :=
  ∃ (record : Store inner → Store inner × code.Path)
    (actual : Store inner → UnitaryOperator inner.register),
    (∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State inner Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord code record actual environment Reference state) ∧
    ∀ caller store, lift.ReadsAs caller store →
      lift.ReadsAs (update caller) (record store).1 ∧
      actual store = cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
        (selected caller)

/-- Push arbitrary scratch words and pop them from the actual returned Store. -/
lemma scoped_record (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix outer inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    (law : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separate : cells.TransportSeparated lift)
      (same : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix outer inner),
      Projects environment update selected lift same
        (body cells distinct lift separate same extension)) :
    let code := withCellsWithQuantumWires
      (model := .quantum gates oracles operations services) outer shapes body
    ∃ record : Store outer → Store outer × code.Path,
      (∀ store, (record store).1 = update store) ∧
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State outer Reference (services.HiddenState × History)),
        Circuit.ExecutesStoreUnitaryRecord code record selected environment Reference state := by
  intro code
  have released : Projects environment update selected (Transport.id outer) rfl code := by
    apply withCellsWithQuantumWiresFrom_property
      (model := .quantum gates oracles operations services) (Transport.id outer) rfl shapes body
      (fun {_} => Projects environment update selected) _ law
    intro inner lift _ key shape fresh child available
    obtain ⟨record, actual, executes, projects⟩ := available
    refine ⟨Circuit.workspaceStoreRecord (model := .quantum gates oracles operations services)
      key shape fresh child record, fun store => actual (store.pushWorkspace key shape fresh),
      ?_, ?_⟩
    · exact Circuit.execute_workspaceStoreUnitaryRecord environment key shape fresh
        child record actual executes
    · intro caller store reads
      have after := projects caller (store.pushWorkspace key shape fresh)
        (lift.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
      exact ⟨lift.workspaceTransport_readsAs_popWorkspace key shape fresh after.1, after.2⟩
  obtain ⟨record, actual, executes, projects⟩ := released
  have final := fun store => projects store store (Transport.workspaceTransport_readsAs_id store)
  have same : actual = selected := funext (fun store => (final store).2)
  refine ⟨record, fun store => Transport.workspaceTransport_readsAs_id_iff.mp (final store).1,
    ?_⟩
  rw [← same]
  exact executes

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
