/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Circuit
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-!
# Actual table allocation retaining the complete quantum wire record

The same five arrays and paid builder precede the actual point kernel.
The kernel receives the unchanged ordered physical wires and the real
fresh table references. Allocation-permitted kernels retain their actual
inner workspaces; allocation-free kernels use the original identity
embedding. The wrapper adds the same lexical table workspaces.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

local notation "Model" => ExecutionModel.quantum gates oracles operations services

/-- Permission widening retains the original native embedding and the actual allocating body. -/
private def quantumTableBody {ctx : RuntimeCtx .quantum} :
    {allowAllocation : Bool} → Circuit Model ctx ctx allowAllocation → Circuit Model ctx ctx
  | false, body => .embed (ContextEmbedding.identity ctx) body
  | true, body => body

/-- Five constructed arrays surround the actual kernel on the same physical bank. -/
def Frame.withConstructedQuantumTables [BitWord.Selected Model]
    {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat} {allowAllocation : Bool}
    (frame : Frame ctx wordWidth rowCount) (spec : ModulusSpec wordWidth) (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      ctx.quantumLayout.wires = inner.quantumLayout.wires →
      WorkspacePrefix ctx inner →
      TableFrame inner wordWidth (2 ^ window) → Circuit Model inner inner allowAllocation) :
    Circuit Model ctx ctx :=
  withCellsWithQuantumWires (model := Model) ctx (tableShapes wordWidth (2 ^ window))
    fun cells distinct lift separated same extension =>
      let table := frame.tableFrame lift cells distinct separated row
      .seq (table.circuit spec)
        (quantumTableBody (body lift (quantumLayout_wires_of_quantumWires same) extension table))

/-- Allocation-free callers have exactly the original table scope and identity-embedded body. -/
lemma Frame.withConstructedQuantumTables_native_eq [BitWord.Selected Model]
    {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat}
    (frame : Frame ctx wordWidth rowCount) (spec : ModulusSpec wordWidth) (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      ctx.quantumLayout.wires = inner.quantumLayout.wires →
      WorkspacePrefix ctx inner →
      TableFrame inner wordWidth (2 ^ window) → Circuit Model inner inner false) :
    frame.withConstructedQuantumTables spec row body =
      withCellsWithQuantumWires (model := Model) ctx (tableShapes wordWidth (2 ^ window))
        (fun cells distinct lift separated same extension =>
          let table := frame.tableFrame lift cells distinct separated row
          .seq (table.circuit spec)
            (.embed (ContextEmbedding.identity _)
              (body lift (quantumLayout_wires_of_quantumWires same) extension table))) := rfl

/-- Allocating callers execute the supplied code directly after the actual builder. -/
lemma Frame.withConstructedQuantumTables_allocating_eq [BitWord.Selected Model]
    {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat}
    (frame : Frame ctx wordWidth rowCount) (spec : ModulusSpec wordWidth) (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      ctx.quantumLayout.wires = inner.quantumLayout.wires →
      WorkspacePrefix ctx inner →
      TableFrame inner wordWidth (2 ^ window) → Circuit Model inner inner true) :
    frame.withConstructedQuantumTables spec row body =
      withCellsWithQuantumWires (model := Model) ctx (tableShapes wordWidth (2 ^ window))
        (fun cells distinct lift separated same extension =>
          let table := frame.tableFrame lift cells distinct separated row
          .seq (table.circuit spec)
            (body lift (quantumLayout_wires_of_quantumWires same) extension table)) := rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer
