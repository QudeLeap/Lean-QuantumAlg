/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # The same mathematical reference factor traces out through the paid sparse window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical.Window.Source
open ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (environment : (Call.Control.model services).Environment)

private def WindowReferenceTrace (code : Circuit (Call.Control.model services) ctx ctx true) :
    Prop :=
  ∀ (Reference Frame : Register) {History : Type} [Fintype History]
    (state : State ctx (Frame.prod Reference) (services.HiddenState × History)),
    code.execute environment Reference state.forgetReferenceFrame =
      (code.execute environment (Frame.prod Reference) state).forgetReferenceFrame

private lemma window_reference_trace_seq
    {first second : Circuit (Call.Control.model services) ctx ctx true}
    (head : WindowReferenceTrace environment first) (tail : WindowReferenceTrace environment
      second) :
    WindowReferenceTrace environment (first.seq second) :=
  window_source_sequence_partialTrace environment first second head tail

private lemma strict_window_reference_trace
    (code : Circuit (Call.Control.model services) ctx ctx false) :
    WindowReferenceTrace environment (.embed (ContextEmbedding.identity ctx) code) := by
  intro Reference Frame History _ state
  have small := Circuit.execute_identity_embed (allowAllocation := true)
    code environment Reference state.forgetReferenceFrame
  have large := Circuit.execute_identity_embed (allowAllocation := true)
    code environment (Frame.prod Reference) state
  exact small.trans ((Circuit.execute_forgetReferenceFrame code environment state).trans
    (congrArg ExecutionState.forgetReferenceFrame large.symm))

private lemma allocated_window_reference_trace (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
      Circuit (Call.Control.model services) inner inner true)
    (actual : ∀ {inner} cells distinct lift separated same extension,
      WindowReferenceTrace environment (body (inner := inner) cells distinct lift separated same
        extension)) :
    WindowReferenceTrace environment (withCellsWithQuantumWires
      (model := Call.Control.model services) ctx shapes body) := by
  unfold withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_property (model := Call.Control.model services)
    (Transport.id ctx) rfl shapes body
    (fun {inner} _ _ code => WindowReferenceTrace (ctx := inner) environment code) ?_ actual
  intro inner lift same key shape fresh code child
  exact window_source_workspace_partialTrace environment key shape fresh code child

private lemma paid_row_reference_trace {capacity width : Nat}
    (table : TableFrame ctx capacity (2 ^ width)) (spec : ModulusSpec capacity) :
    WindowReferenceTrace environment (table.runtimeCircuit (model := Call.Control.model
      services)) :=
  by
  intro Reference Frame History _ state
  rw [table.runtimeCircuit_execute spec environment, table.runtimeCircuit_execute spec environment]
  exact classical_trace state _

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
