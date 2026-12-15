/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Protected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.OperandTransport

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain

/-! # Original paid operands at each retained opening-window position. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalWorkspace Sampling Sampling.Recovery
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Source.PreparedReset Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private abbrev firstRetainedOperand (index : WindowIndex (scalarWidth + 4)) :=
  let original := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial index
  MeasurementCells.liftInput 2 (divisionOperands original.frame original.row)
    (retryPositionsCount scalarWidth)

private lemma retry_operand_is_retained (index : WindowIndex (scalarWidth + 4)) :
    (retryTransport base capacity scalarWidth empty).liftInput
      (firstRetainedOperand base capacity scalarWidth empty params within odd nontrivial index) =
    retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial index := by
  let original := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial index
  let count := retryPositionsCount scalarWidth
  let move := retryTransport base capacity scalarWidth empty
  exact division_operands_transport_after_measurement original.frame original.row count move

private lemma first_retained_operand_is_current (index : WindowIndex (scalarWidth + 4)) :
    let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial index
    firstRetainedOperand base capacity scalarWidth empty params within odd nontrivial index =
      divisionOperands bank.frame bank.row := by
  let original := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial index
  exact division_operands_after_measurement original.frame original.row
    (retryPositionsCount scalarWidth)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
