/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Reset.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reserve
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback

/-! # The real reset, table and feedback terminate in one prepared pure record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open ClassicalAlgorithms.Modular Query.Sparse.Sequence

noncomputable section

private def feedback_from_actual_pure_record {table : RuntimeCtx .quantum}
    (capacity low : Nat) (Reference : Register) {Record : Type} [Fintype Record]
    (input : State table Reference Record) {entry : Store table × Record}
    {basis : (table.register.prod Reference).Index}
    (same : input = MeasurementCells.retainedSingleton entry
      (DensityOperator.ofPure (NormalizedVector.ket basis))) :=
  let anchor := congrArg (feedbackTerminalInput capacity low Reference) same
  let pushed := (feedback_terminal_pure_record capacity low Reference entry basis).down
  PLift.up (anchor.trans pushed)

private def bank_head_pure_record {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (high + low + 1))
    (scratch : CWriteRef outer (.finite 2)) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (spec : ModulusSpec capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (original : Store outer × (services.HiddenState × History))
    (basis : (outer.register.prod Reference).Index)
    (clear : ∀ bit, basis.1 (ports.wires bit) = 0) :=
  let reset := chronologicalZeroResetRecord ports scratch services original.1
  let resetEntry := (reset.1, (original.2.1, (original.2.2, reset.2)))
  let cleared := (chronological_reset_pure_record ports scratch services environment
    Reference original basis clear).down
  let pay := bank.commonTerminalPaidState services environment Reference
    (History := History × (actualWindowResetCode ports scratch services).Path)
  let loaded := (paid_table_pure_record bank services environment spec Reference
    resetEntry basis).down
  let composed := (congrArg pay cleared).trans loaded
  (feedback_from_actual_pure_record capacity low Reference _ composed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
