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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand

/-! # The actual first sampling window preserves each retained paid operand. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalWorkspace Sampling Sampling.Recovery
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Source.PreparedReset Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

variable {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (witness : Input.Witness capacity scalarWidth)

-- The opening window compares the retained operand across two dependent window indices.
private lemma opening_window_keeps_operand
    (paid current : WindowIndex (Nat.add scalarWidth 4)) :
    let read := firstRetainedOperand base capacity scalarWidth empty params within odd
      nontrivial paid
    CircuitReadSupport environment read (RetryPaidOperandDomain capacity scalarWidth witness paid)
      (chronologicalWindowCode base capacity scalarWidth empty params within odd
        nontrivial services current) := by
  let selected := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial paid
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within
    odd nontrivial current
  let read := divisionOperands selected.frame selected.row
  let ready := RetryPaidOperandDomain capacity scalarWidth witness paid
  let fit := chronological_window_within current capacity
  let work := division_operands_work_free selected.frame selected.row
  let support := @retained_window_reads params capacity _ _ _
    (chronologicalPreparedContext base capacity scalarWidth empty) bank
    (Nat.add scalarWidth 4) (divisionOperandShape capacity) read current.start fit services
    environment ready witness.curve.field
  exact support work


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
