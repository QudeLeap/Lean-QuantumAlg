/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset
import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record

/-! # Zero-wire support through the actual classical allocation and paid table execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Source

/-- A real workspace push retains every entry of the original zero-wire support. -/
private lemma actual_workspace_push_wire_supported {ctx : RuntimeCtx .quantum}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History) (focus : Fin ctx.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported (ctx := ctx.addWorkspace key shape fresh)
      focus 0 (state.pushWorkspace key shape fresh) := by
  classical
  intro result left right refLeft refRight outside
  have action := State.state_pushWorkspace_as_mapClassical key shape fresh Reference state
  apply (congrArg (fun later : State (ctx.addWorkspace key shape fresh) Reference History =>
    (later.block result).matrix (left, refLeft) (right, refRight)) action).trans
  by_contra nonzero
  obtain ⟨original, _, present⟩ := ExecutionState.mapClassical_matrix_entry_ne_zero_source
    state _ result (left, refLeft) (right, refRight) nonzero
  exact present (supported original left right refLeft refRight outside)

/-- The literal terminal allocation source retains support on the same physical system. -/
private lemma actual_terminal_state_wire_supported {ctx : RuntimeCtx .quantum}
    (shapes : List CShape) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History) (focus : Fin ctx.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    let frame := AllocationSource.terminalFrameFrom (Transport.id ctx) rfl shapes
    QuditShift.WireSupported
      (positionsOfEqualWires ctx.quantumLayout frame.1.quantumLayout frame.2.layoutWires focus) 0
      (AllocationSource.terminalStateFrom (Transport.id ctx) rfl Reference shapes state) := by
  let frame := AllocationSource.terminalFrameFrom (Transport.id ctx) rfl shapes
  refine (AllocationSource.terminalState_allowed (Transport.id ctx) rfl Reference
    (fun {inner} _ current => ∀ same : ctx.quantumWires = inner.quantumWires,
      QuditShift.WireSupported
        (positionsOfEqualWires ctx.quantumLayout inner.quantumLayout
          (quantumLayout_wires_of_quantumWires same) focus) 0 current)
    ?_ shapes state ?_) frame.2.same
  · intro inner _ key shape fresh current kept same
    exact actual_workspace_push_wire_supported key shape fresh Reference current
      (positionsOfEqualWires ctx.quantumLayout inner.quantumLayout
        (quantumLayout_wires_of_quantumWires same) focus) (kept same)
  · intro same
    have position : positionsOfEqualWires ctx.quantumLayout ctx.quantumLayout
        (quantumLayout_wires_of_quantumWires same) focus = focus := by
      apply Fin.ext
      rfl
    exact Eq.mpr (congrArg (fun wire : Fin ctx.systemCount =>
      QuditShift.WireSupported wire 0 state) position) supported

/-- The paid runtime table changes real records and retains each full quantum support row. -/
private lemma actual_runtime_table_wire_supported {ctx : RuntimeCtx .quantum}
    {capacity count : Nat} (table : TableFrame ctx capacity (2 ^ count))
    (spec : ModulusSpec capacity) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (focus : Fin ctx.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported focus 0
      ((table.runtimeCircuit (model := Call.Control.model services)).execute
        environment Reference state) := by
  classical
  intro result left right refLeft refRight outside
  have action := table.runtimeCircuit_execute (model := Call.Control.model services)
    spec environment Reference state
  apply (congrArg (fun later : State ctx Reference
      (services.HiddenState × (History ×
        (table.runtimeCircuit (model := Call.Control.model services)).Path)) =>
    (later.block result).matrix (left, refLeft) (right, refRight)) action).trans
  by_contra nonzero
  obtain ⟨original, _, present⟩ := ExecutionState.mapClassical_matrix_entry_ne_zero_source
    state _ result (left, refLeft) (right, refRight) nonzero
  exact present (supported original left right refLeft refRight outside)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
