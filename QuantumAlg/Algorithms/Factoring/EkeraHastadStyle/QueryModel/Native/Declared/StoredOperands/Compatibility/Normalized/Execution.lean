/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalized.Body
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Supported
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation

/-! # The original complete Store and local operator after all actual scopes close -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {outer : RuntimeCtx .quantum} {N : Nat}
  (wires : (layout N).wires = outer.quantumLayout.wires)
  (parameter : CInputRef outer (ParameterShape N))
  (environment : (model N).Environment)

private abbrev innerWires {inner : RuntimeCtx .quantum}
    (same : outer.quantumWires = inner.quantumWires) :
    (layout N).wires = inner.quantumLayout.wires :=
  wires.trans (quantumLayout_wires_of_quantumWires same)

private def normalizationLaw {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (code : Circuit (model N) inner inner) : Prop :=
  ∃ record : Store inner → Store inner × code.Path,
    Circuit.HasStoreUnitaryRecordOn (fun _ => True) code record
      (oldStageOperator (innerWires wires same) (lift.liftInput parameter) environment)
      environment ∧
    ∀ caller store, lift.ReadsAs caller store → lift.ReadsAs caller (record store).1

private lemma normalizationLaw_workspace {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (code : Circuit (model N) (inner.addWorkspace key shape fresh)
      (inner.addWorkspace key shape fresh))
    (after : normalizationLaw wires parameter environment
      (lift.underWorkspace key shape fresh) (quantumWires_same_underWorkspace same key shape fresh)
      code) :
    normalizationLaw wires parameter environment lift same
      (Circuit.workspace (model := model N) inner key shape fresh code) := by
  obtain ⟨record, actual, preserved⟩ := after
  let next := lift.underWorkspace key shape fresh
  let childWires := innerWires wires (quantumWires_same_underWorkspace same key shape fresh)
  let childOperator := oldStageOperator childWires (next.liftInput parameter) environment
  have installed := Circuit.HasStoreUnitaryRecordOn.workspace environment key shape fresh code
    (fun _ => True) (fun _ => True) record childOperator actual (fun _ _ => trivial)
  refine ⟨_, installed.congr_operator ?_, ?_⟩
  · intro store _
    simp only [childOperator, oldStageOperator, next, Transport.liftInput_underWorkspace,
      Store.read_pushWorkspace_underWorkspace]
    rfl
  · intro caller store reads
    exact lift.workspaceTransport_readsAs_popWorkspace key shape fresh
      (preserved caller (store.pushWorkspace key shape fresh)
        (lift.workspaceTransport_readsAs_pushWorkspace key shape fresh reads))

private lemma normalizationLaw_leaf {inner : RuntimeCtx .quantum}
    (input : Input N) (cells : Cells inner (normalizationShapes N)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift)
    (same : outer.quantumWires = inner.quantumWires) :
    normalizationLaw wires parameter environment lift same
      (normalizedStageBody cells (innerWires wires same) (lift.liftInput parameter)) := by
  have rawFree := Cells.workspaceCells_cellAt_transport_avoids cells lift separated parameter 0
  obtain ⟨record, actual, preserves⟩ := normalizedStageBody_storeUnitaryRecord cells
    (innerWires wires same) (lift.liftInput parameter) environment input distinct rawFree
  refine ⟨record, actual, ?_⟩
  intro caller store prior shape observer
  exact (preserves store (lift.liftInput observer)
    (Cells.workspaceCells_cellAt_transport_avoids cells lift separated observer 0)
    (Cells.workspaceCells_cellAt_transport_avoids cells lift separated observer 1)
    (Cells.workspaceCells_cellAt_transport_avoids cells lift separated observer 2)).trans
    (prior observer)

/-- The true compatibility stage preserves all caller stores and every incoming reference. -/
lemma normalizedStage_storeUnitaryRecord (input : Input N) :
    ∃ record : Store outer → Store outer × (normalizedStage wires parameter).Path,
      Circuit.HasStoreUnitaryRecordOn (fun _ => True)
        (normalizedStage wires parameter) record
        (oldStageOperator wires parameter environment) environment ∧
      ∀ store, (record store).1 = store := by
  have actual := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id outer) rfl (normalizationShapes N)
    (fun cells _ lift _ same _ =>
      normalizedStageBody cells (innerWires wires same) (lift.liftInput parameter))
    (normalizationLaw wires parameter environment)
    (normalizationLaw_workspace wires parameter environment)
    (fun cells distinct lift separated same _ =>
      normalizationLaw_leaf wires parameter environment input cells distinct lift separated same)
  obtain ⟨record, actual, preserved⟩ := actual
  refine ⟨record, ?_, ?_⟩
  · simpa only [normalizedStage, withCellsWithQuantumWires, Transport.liftInput_id] using actual
  · intro store
    exact Transport.workspaceTransport_readsAs_id_iff.mp
      (preserved store store (Transport.workspaceTransport_readsAs_id store))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
