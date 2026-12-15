/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Stage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Supported
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-! # The actual scoped operator retains the full Store and arbitrary Reference -/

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

private def canonicalScopeLaw {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (code : Circuit (model N) inner inner) : Prop :=
  ∃ record : Store inner → Store inner × code.Path,
    Circuit.HasStoreUnitaryRecordOn
      (canonicalInputs (lift.liftInput modulus) (lift.liftInput parameter))
      code record
      (oldStageOperator (inScopeWires wires same) (lift.liftInput parameter) environment)
      environment ∧
    ∀ caller store, lift.ReadsAs caller store → lift.ReadsAs caller (record store).1

private lemma canonicalScopeLaw_workspace {inner : RuntimeCtx .quantum}
    (lift : Transport outer inner) (same : outer.quantumWires = inner.quantumWires)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (code : Circuit (model N) (inner.addWorkspace key shape fresh)
      (inner.addWorkspace key shape fresh))
    (after : canonicalScopeLaw wires modulus parameter environment
      (lift.underWorkspace key shape fresh) (quantumWires_same_underWorkspace same key shape fresh)
        code) :
    canonicalScopeLaw wires modulus parameter environment lift same
      (Circuit.workspace (model := model N) inner key shape fresh code) := by
  obtain ⟨record, actual, preserved⟩ := after
  let next := lift.underWorkspace key shape fresh
  let childWires := inScopeWires wires (quantumWires_same_underWorkspace same key shape fresh)
  let allowed := canonicalInputs (lift.liftInput modulus) (lift.liftInput parameter)
  let innerAllowed := canonicalInputs (next.liftInput modulus) (next.liftInput parameter)
  let childOperator := oldStageOperator childWires (next.liftInput parameter) environment
  have admits (store : Store inner) (legal : allowed store) :
      innerAllowed (store.pushWorkspace key shape fresh) := by
    let pushed := store.pushWorkspace key shape fresh
    have modulusRead : pushed.read (next.liftInput modulus) = store.read (lift.liftInput modulus) :=
      (congrArg pushed.read (Transport.liftInput_underWorkspace lift key shape fresh modulus)).trans
        (Store.read_pushWorkspace_underWorkspace store key shape fresh (lift.liftInput modulus))
    have parameterRead :
        pushed.read (next.liftInput parameter) = store.read (lift.liftInput parameter) :=
      (congrArg pushed.read
        (Transport.liftInput_underWorkspace lift key shape fresh parameter)).trans
        (Store.read_pushWorkspace_underWorkspace store key shape fresh (lift.liftInput parameter))
    have reduced := congrArg (fun value : (ParameterShape N).Value => value.first.toNat)
      parameterRead
    exact ⟨(congrArg CShape.Value.toNat modulusRead).trans legal.1, reduced.trans_lt legal.2⟩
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

include input in
private lemma canonicalScopeLaw_leaf {inner : RuntimeCtx .quantum}
    (cells : Cells inner (operandShapes N)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separate : cells.TransportSeparated lift)
    (same : outer.quantumWires = inner.quantumWires) :
    canonicalScopeLaw wires modulus parameter environment lift same
      (scopedBody wires modulus parameter cells lift same) := by
  let target := targetCells cells
  let liftedModulus := lift.liftInput modulus
  let liftedParameter := lift.liftInput parameter
  let childWires := inScopeWires wires same
  refine ⟨paidStageRecord childWires liftedModulus liftedParameter target, ?_, ?_⟩
  · exact paidStage_canonicalStoreUnitaryRecord childWires liftedModulus liftedParameter target
      input environment (targetCells_distinct cells distinct)
      (targetCells_avoid cells lift separate modulus)
  · intro caller store reads shape observer
    change ((StoredTarget.setupStepForOracle (paidOracle N) liftedModulus liftedParameter
      target store).1).read (lift.liftInput observer) = caller.read observer
    rw [StoredTarget.setupForOracle_read_other liftedModulus liftedParameter target
      (paidOracle N) store (lift.liftInput observer)
      (targetCells_avoid cells lift separate observer)]
    exact reads observer

include input in
/-- The actual scoped stage has the original physical operator on all canonical generators,
and its complete recorded final Store retains every caller read. -/
lemma scopedStage_canonicalStoreUnitaryRecord :
    ∃ record : Store outer → Store outer × (scopedStage wires modulus parameter).Path,
      Circuit.HasStoreUnitaryRecordOn (canonicalInputs modulus parameter)
        (scopedStage wires modulus parameter) record
        (oldStageOperator wires parameter environment) environment ∧
      ∀ caller store, (Transport.id outer).ReadsAs caller store →
        (Transport.id outer).ReadsAs caller (record store).1 := by
  have installed := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id outer) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (canonicalScopeLaw wires modulus parameter environment)
    (canonicalScopeLaw_workspace wires modulus parameter environment)
    (fun cells distinct lift separate same _ =>
      canonicalScopeLaw_leaf wires modulus parameter input environment cells distinct lift
        separate same)
  obtain ⟨record, loaded, kept⟩ := installed
  refine ⟨record, ?_, kept⟩
  simpa only [scopedStage, withCellsWithQuantumWires, Transport.liftInput_id] using loaded

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
