/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Runtime
import all QuantumAlg.Core.Execution.Instrument.Comparison.Workspace.Frame
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # Replacing a table consumer preserves the full actual construction and workspace scope -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer

open Execution ClassicalWorkspace

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
local notation "Model" => ExecutionModel.quantum gates oracles operations services

variable [chosen : BitWord.Selected (.quantum gates oracles operations services)]
  {ctx : RuntimeCtx .quantum} {width window rows : Nat}

private abbrev RuntimeTableContinuation (model : ExecutionModel) (ctx : RuntimeCtx model.kind)
    (width window : Nat) :=
  ∀ {inner : RuntimeCtx model.kind}, Transport ctx inner →
    ctx.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix ctx inner →
    TableFrame inner width (2 ^ window) → Circuit model inner inner

include chosen in
private def constructedTableStage (frame : Frame ctx width rows) (row : Fin rows)
    (body : RuntimeTableContinuation Model ctx width window)
    {inner : RuntimeCtx .quantum}
    (allocation : QuantumAllocationFrame ctx ctx inner (tableShapes width (2 ^ window))) :
    Circuit Model inner inner :=
  let table := frame.tableFrame allocation.transport allocation.cells allocation.distinct
    allocation.separated row
  (table.runtimeCircuit (model := Model)).seq
    (body allocation.transport allocation.layoutWires allocation.extension
    table)

include chosen in
private lemma constructed_runtime_tables_same_store (frame : Frame ctx width rows) (row : Fin rows)
    (first second : RuntimeTableContinuation Model ctx width window)
    (environment : ExecutionModel.Environment Model)
    (same : ∀ {inner : RuntimeCtx .quantum} (lift : Transport ctx inner)
      (wires : ctx.quantumLayout.wires = inner.quantumLayout.wires)
      (extension : WorkspacePrefix ctx inner) (table : TableFrame inner width (2 ^ window)),
      Circuit.SameOutcomes environment
        (left := first lift wires extension table) (right := second lift wires extension table)
        (fun _ => ()) (fun _ => ())) :
    Circuit.SameOutcomes environment
      (left := frame.withConstructedRuntimeQuantumTables row first)
      (right := frame.withConstructedRuntimeQuantumTables row second)
        (fun _ => ()) (fun _ => ()) := by
  refine withQuantumAllocationFrame_sameStore (model := Model) (ctx := ctx) environment
    (tableShapes width (2 ^ window)) (constructedTableStage frame row first)
    (constructedTableStage frame row second) ?_
  intro inner allocation
  let table := frame.tableFrame allocation.transport allocation.cells allocation.distinct
    allocation.separated row
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.reflStore environment (table.runtimeCircuit (model := Model)))
    (same allocation.transport allocation.layoutWires allocation.extension table)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer
