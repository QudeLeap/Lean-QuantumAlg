/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Supported
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-!
# Complete supported execution of the scope and actual original operator

The actual four lexical pushes preserve the admitted borrowed modulus and
sampled parameter. After the paid stage, the actual pops restore every caller
read while retaining the full chronological history and Reference.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {outer : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = outer.quantumLayout.wires)
    (modulus : CInputRef outer (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef outer (ParameterShape N))
    (input : Input N) (environment : (model N).Environment)

private abbrev inScopeWires {inner : RuntimeCtx .quantum}
    (same : outer.quantumWires = inner.quantumWires) :
    (layout N).wires = inner.quantumLayout.wires :=
  wires.trans (quantumLayout_wires_of_quantumWires same)

private def scopeLaw {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (code : Circuit (model N) inner inner) : Prop :=
  ∃ record : Store inner → Store inner × code.Path,
    Circuit.HasStoreUnitaryRecordOn
      (validInputs (lift.liftInput modulus) (lift.liftInput parameter) input)
      code record
      (oldStageOperator (inScopeWires wires same) (lift.liftInput parameter) environment)
      environment ∧
    ∀ caller store, lift.ReadsAs caller store → lift.ReadsAs caller (record store).1

private lemma scopeLaw_workspace {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (code : Circuit (model N) (inner.addWorkspace key shape fresh)
      (inner.addWorkspace key shape fresh))
    (after : scopeLaw wires modulus parameter input environment
      (lift.underWorkspace key shape fresh) (quantumWires_same_underWorkspace same key shape fresh)
        code) :
    scopeLaw wires modulus parameter input environment lift same
      (Circuit.workspace (model := model N) inner key shape fresh code) := by
  obtain ⟨record, actual, preserved⟩ := after
  let next := lift.underWorkspace key shape fresh
  let childWires := inScopeWires wires (quantumWires_same_underWorkspace same key shape fresh)
  let allowed := validInputs (lift.liftInput modulus) (lift.liftInput parameter) input
  let innerAllowed := validInputs (next.liftInput modulus) (next.liftInput parameter) input
  let childOperator := oldStageOperator childWires (next.liftInput parameter) environment
  have admits (store : Store inner) (legal : allowed store) :
      innerAllowed (store.pushWorkspace key shape fresh) := by
    simpa only [allowed, innerAllowed, next, validInputs, Transport.liftInput_underWorkspace,
      Store.read_pushWorkspace_underWorkspace] using legal
  have new := Circuit.HasStoreUnitaryRecordOn.workspace environment key shape fresh code
    allowed innerAllowed record childOperator actual admits
  refine ⟨_, new.congr_operator ?_, ?_⟩
  · intro store _
    simp only [childOperator, oldStageOperator, next, Transport.liftInput_underWorkspace,
      Store.read_pushWorkspace_underWorkspace]
    rfl
  · intro caller store reads
    exact lift.workspaceTransport_readsAs_popWorkspace key shape fresh
      (preserved caller (store.pushWorkspace key shape fresh)
        (lift.workspaceTransport_readsAs_pushWorkspace key shape fresh reads))

private lemma scopeLaw_leaf {inner : RuntimeCtx .quantum}
    (cells : Cells inner (operandShapes N)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separate : cells.TransportSeparated lift)
    (same : outer.quantumWires = inner.quantumWires) :
    scopeLaw wires modulus parameter input environment lift same
      (scopedBody wires modulus parameter cells lift same) := by
  let target := targetCells cells
  let liftedModulus := lift.liftInput modulus
  let liftedParameter := lift.liftInput parameter
  let childWires := inScopeWires wires same
  refine ⟨paidStageRecord childWires liftedModulus liftedParameter target, ?_, ?_⟩
  · exact paidStage_storeUnitaryRecord childWires liftedModulus liftedParameter target input
      environment (targetCells_distinct cells distinct)
      (targetCells_avoid cells lift separate modulus)
  · intro caller store reads shape observer
    change ((StoredTarget.setupStepForOracle (paidOracle N) liftedModulus liftedParameter
      target store).1).read (lift.liftInput observer) = caller.read observer
    rw [StoredTarget.setupForOracle_read_other liftedModulus liftedParameter target
      (paidOracle N) store (lift.liftInput observer)
      (targetCells_avoid cells lift separate observer)]
    exact reads observer

/-- The actual scoped stage has the original physical operator on all supported inputs,
and its complete recorded final Store retains every caller read. -/
lemma scopedStage_storeUnitaryRecord :
    ∃ record : Store outer → Store outer × (scopedStage wires modulus parameter).Path,
      Circuit.HasStoreUnitaryRecordOn (validInputs modulus parameter input)
        (scopedStage wires modulus parameter) record
        (oldStageOperator wires parameter environment) environment ∧
      ∀ caller store, (Transport.id outer).ReadsAs caller store →
        (Transport.id outer).ReadsAs caller (record store).1 := by
  have installed := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id outer) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (scopeLaw wires modulus parameter input environment)
    (scopeLaw_workspace wires modulus parameter input environment)
    (fun cells distinct lift separate same _ =>
      scopeLaw_leaf wires modulus parameter input environment cells distinct lift separate same)
  obtain ⟨record, loaded, kept⟩ := installed
  refine ⟨record, ?_, kept⟩
  simpa only [scopedStage, withCellsWithQuantumWires, Transport.liftInput_id] using loaded

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
