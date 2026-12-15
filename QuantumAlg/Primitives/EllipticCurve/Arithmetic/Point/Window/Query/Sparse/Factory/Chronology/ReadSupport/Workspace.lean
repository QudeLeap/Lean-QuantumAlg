/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Terminal.State
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-! # The existing terminal workspace release preserves every lifted caller read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Source.PreparedReset

noncomputable section

private lemma terminal_pop_read_support
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {outer ctx : RuntimeCtx .quantum}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) {History : Type} [Fintype History]
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes),
      cells.Distinct → (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    {shape : CShape} (read : CInputRef outer shape) (valid : shape.Value → Prop)
    (state : State (AllocationSource.terminalFrameFrom transport same shapes).1 Reference
      (services.HiddenState × (History ×
        (AllocationSource.terminalCircuit (model := .quantum gates oracles operations services)
          transport same shapes body).Path)))
    (supported : ReadSupport state
      ((AllocationSource.terminalFrameFrom transport same shapes).2.transport.liftInput read)
      valid) :
    ReadSupport (@AllocationSource.popTerminalCircuitState
      (.quantum gates oracles operations services) outer ctx transport same Reference
      History inferInstance shapes body state) (transport.liftInput read) valid := by
  induction shapes generalizing ctx with
  | nil => exact supported
  | cons cell shapes ih =>
      let frame := AllocationSource.terminalFrameFrom transport same shapes
      let key := frame.1.canonicalFreshKey
      let fresh := frame.1.canonicalFreshKey_fresh
      let observed := frame.2.transport.liftInput read
      have lifted := Transport.liftInput_underWorkspace frame.2.transport key cell fresh read
      have current : ReadSupport state (observed.underWorkspace key cell fresh) valid := by
        intro returned mass
        exact (congrArg (fun input => valid (returned.1.read input)) lifted).mp
          (supported returned mass)
      let previous := @quantumCellBody (.quantum gates oracles operations services)
        outer ctx cell shapes body
      exact ih transport same previous
        (State.popWorkspace key cell fresh state)
        (popWorkspace_read_support key cell fresh observed valid state current)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
