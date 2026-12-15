/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Entry

/-! # Caller-read support through the literal tail-first lexical allocator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace

noncomputable section

private lemma terminal_circuit_read_support {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (environment : (Call.Control.model services).Environment)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes),
      cells.Distinct → (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (Call.Control.model services) inner inner)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (terminal :
      let frame := AllocationSource.terminalFrameFrom (Transport.id ctx) rfl shapes
      CircuitReadSupport environment (frame.2.transport.liftInput read) valid
        (AllocationSource.terminalCircuit (model := Call.Control.model services)
          (Transport.id ctx) rfl shapes body)) :
    CircuitReadSupport environment read valid
      (withCellsWithQuantumWires (model := Call.Control.model services) ctx shapes body) := by
  intro Reference History _ state supported
  unfold withCellsWithQuantumWires
  rw [AllocationSource.execute_eq_popTerminalState (model := Call.Control.model services)
    (Transport.id ctx) rfl shapes body environment Reference state]
  have pushed := terminal_read_supported Reference read valid shapes state supported
  have kept := terminal Reference History _ pushed
  have popped := terminal_pop_read_support (Transport.id ctx) rfl Reference shapes body read
    valid _ kept
  simpa only [Transport.liftInput_id] using popped

private lemma identity_embed_read_support {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (environment : (Call.Control.model services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (child : Circuit (Call.Control.model services) ctx ctx false)
    (supported : CircuitReadSupport environment read valid child) :
    CircuitReadSupport environment read valid
      (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) child) := by
  intro Reference History _ state initial
  rw [Circuit.execute_identity_embed]
  exact supported Reference History state initial

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
