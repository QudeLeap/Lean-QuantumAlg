/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands

/-! # A paid operand read follows the actual measurement and verification allocations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution ClassicalWorkspace Query.Sparse.Source Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private lemma division_operands_after_measurement
    {ctx : RuntimeCtx .quantum} {width rowCount : Nat}
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount) (count : Nat) :
    MeasurementCells.liftInput 2 (divisionOperands frame row) count =
      divisionOperands (frame.transport (windowResultTransport ctx count)) row :=
  (retained_transport_lifts (divisionOperands frame row) count).symm.trans
    (divisionOperands_liftInput frame (windowResultTransport ctx count) row)

private lemma division_operands_transport_after_measurement
    {ctx endCtx : RuntimeCtx .quantum} {width rowCount : Nat}
    (frame : Outer.Frame ctx width rowCount) (row : Fin rowCount) (count : Nat)
    (next : Transport (MeasurementCells.context ctx 2 count) endCtx) :
    next.liftInput (MeasurementCells.liftInput 2 (divisionOperands frame row) count) =
      divisionOperands ((frame.transport (windowResultTransport ctx count)).transport next)
        row := by
  let reserve := windowResultTransport ctx count
  have first := division_operands_after_measurement frame row count
  let moved (read : CInputRef (MeasurementCells.context ctx 2 count)
      (divisionOperandShape width)) := next.liftInput read
  exact (congrArg moved first).trans (divisionOperands_liftInput (frame.transport reserve) next row)

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
