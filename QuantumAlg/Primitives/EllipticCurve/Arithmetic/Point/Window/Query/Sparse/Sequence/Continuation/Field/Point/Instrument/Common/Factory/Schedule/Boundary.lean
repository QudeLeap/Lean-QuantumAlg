/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Classical

/-! # Complete physical support through a real paid table and both lexical sources -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Source

/-- Compose the two true terminal allocations with the same actual paid runtime table execution. -/
private lemma actual_paid_table_feedback_wire_supported
    {outer : RuntimeCtx .quantum} {capacity window : Nat}
    (tableShapes feedbackShapes : List CShape)
    (table : TableFrame
      (AllocationSource.terminalFrameFrom (Transport.id outer) rfl tableShapes).1
      capacity (2 ^ window))
    (spec : ModulusSpec capacity) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (focus : Fin outer.systemCount)
    (supported : QuditShift.WireSupported focus 0 state) :
    let frame := AllocationSource.terminalFrameFrom (Transport.id outer) rfl tableShapes
    let initial := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
      tableShapes state
    let built := (table.runtimeCircuit (model := Call.Control.model services)).execute
      environment Reference initial
    let feedback := AllocationSource.terminalFrameFrom (Transport.id frame.1) rfl feedbackShapes
    let current := AllocationSource.terminalStateFrom (Transport.id frame.1) rfl Reference
      feedbackShapes built
    QuditShift.WireSupported
      (positionsOfEqualWires frame.1.quantumLayout feedback.1.quantumLayout feedback.2.layoutWires
        (positionsOfEqualWires outer.quantumLayout frame.1.quantumLayout frame.2.layoutWires focus))
      0 current := by
  intro frame initial built feedback current
  have allocated := actual_terminal_state_wire_supported tableShapes Reference state focus supported
  have paid := actual_runtime_table_wire_supported table spec services environment Reference initial
    (positionsOfEqualWires outer.quantumLayout frame.1.quantumLayout frame.2.layoutWires focus)
    allocated
  exact actual_terminal_state_wire_supported feedbackShapes Reference built
    (positionsOfEqualWires outer.quantumLayout frame.1.quantumLayout frame.2.layoutWires focus) paid

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
