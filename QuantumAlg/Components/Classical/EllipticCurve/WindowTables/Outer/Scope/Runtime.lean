/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Quantum

/-!
# Paid runtime construction inside the original quantum-preserving table scope

The five arrays have the same lexical lifetime. Their actual builder precedes
the actual continuation, which receives the original structural transport,
complete ordered wire equality and workspace prefix. Persistent caller tables
are consumed directly, without another persistent-table preparation.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

open Execution Modular.NativePower ClassicalAlgorithms.Modular

namespace Outer

open ClassicalWorkspace

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

local notation "Model" => ExecutionModel.quantum gates oracles operations services

/-- Allocation permission follows the original actual table continuation. -/
private def runtimeTableBody {ctx : RuntimeCtx .quantum} :
    {allowAllocation : Bool} → Circuit Model ctx ctx allowAllocation → Circuit Model ctx ctx
  | false, body => .embed (ContextEmbedding.identity ctx) body
  | true, body => body

/-- The same five fresh arrays surround paid construction and the original actual consumer. -/
def Frame.withConstructedRuntimeQuantumTables [BitWord.Selected Model]
    {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat} {allowAllocation : Bool}
    (frame : Frame ctx wordWidth rowCount) (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      ctx.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix ctx inner →
      TableFrame inner wordWidth (2 ^ window) → Circuit Model inner inner allowAllocation) :
    Circuit Model ctx ctx :=
  withCellsWithQuantumWires (model := Model) ctx (tableShapes wordWidth (2 ^ window))
    fun cells distinct lift separated same extension =>
      let table := frame.tableFrame lift cells distinct separated row
      .seq table.runtimeCircuit
        (runtimeTableBody (body lift (quantumLayout_wires_of_quantumWires same) extension table))

/-- The entire original scope is unchanged after removing the unused numerical specification. -/
lemma Frame.withConstructedQuantumTables_eq_runtime [BitWord.Selected Model]
    {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat} {allowAllocation : Bool}
    (frame : Frame ctx wordWidth rowCount) (spec : ModulusSpec wordWidth) (row : Fin rowCount)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      ctx.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix ctx inner →
      TableFrame inner wordWidth (2 ^ window) → Circuit Model inner inner allowAllocation) :
    frame.withConstructedQuantumTables spec row body =
      frame.withConstructedRuntimeQuantumTables row body := rfl

variable [selectedModel : BitWord.Selected (.quantum gates oracles operations services)]
  {ctx : RuntimeCtx .quantum} {wordWidth window rowCount : Nat} {allowAllocation : Bool}
  (frame : Frame ctx wordWidth rowCount) (spec : ModulusSpec wordWidth) (row : Fin rowCount)
  (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
    ctx.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix ctx inner →
    TableFrame inner wordWidth (2 ^ window) →
      Circuit (.quantum gates oracles operations services) inner inner allowAllocation)

include gates oracles operations services selectedModel

/-- Every real allocation, table instruction and consumer event has its original path ledger. -/
lemma Frame.withConstructedRuntimeQuantumTables_eventTrace
    (path : (frame.withConstructedRuntimeQuantumTables row body).Path) :
    (frame.withConstructedRuntimeQuantumTables row body).eventTrace path =
      (frame.withConstructedQuantumTables spec row body).eventTrace path := rfl

/-- The same complete scope preserves every original native resource coordinate. -/
lemma Frame.withConstructedRuntimeQuantumTables_resourcePool
    (path : (frame.withConstructedRuntimeQuantumTables row body).Path) :
    (frame.withConstructedRuntimeQuantumTables row body).resourcePool path =
      (frame.withConstructedQuantumTables spec row body).resourcePool path := rfl

/-- Arbitrary event durations retain the full original scope and consumer depth. -/
lemma Frame.withConstructedRuntimeQuantumTables_depth
    (duration : Resource.Event (.quantum gates oracles operations services) → Nat)
    (path : (frame.withConstructedRuntimeQuantumTables row body).Path) :
    (frame.withConstructedRuntimeQuantumTables row body).depth duration path =
      (frame.withConstructedQuantumTables spec row body).depth duration path := rfl

/-- The actual allocator, complete table builder and every stored consumer arm remain charged. -/
lemma Frame.withConstructedRuntimeQuantumTables_size :
    (frame.withConstructedRuntimeQuantumTables row body).size =
      (frame.withConstructedQuantumTables spec row body).size := rfl

end Outer

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
