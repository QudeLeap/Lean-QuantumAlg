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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Rows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand

/-! # The exact division inputs supply the opening paid-row plaintext domain. -/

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

attribute [local irreducible] Window.Source.signedRowPoint

-- The chronological domain transports the actual selected division read to its retry row.
private lemma initial_operand_domain_at_position (witness : Input.Witness capacity scalarWidth)
    (index : WindowIndex (scalarWidth + 4))
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty))
    (law : chronologicalDivisionDomain (positionForWindowIndex index) witness
      (store.read (chronologicalDivisionRead base capacity scalarWidth empty params within
        odd nontrivial (positionForWindowIndex index)))) :
    RetryPaidOperandDomain capacity scalarWidth witness index
      (store.read (firstRetainedOperand base capacity scalarWidth empty params within
        odd nontrivial index)) := by
  let position := positionForWindowIndex index
  let chronological := sparseIndex position
  let bank := currentBank base capacity scalarWidth empty params within odd nontrivial position
  let offset := retainedStoredOffset base capacity scalarWidth empty
  let second : Bool := chronological.stream.val != 0
  let row := @Window.Source.originalWindowTableIndex scalarWidth chronological
  let point := @Window.Source.signedRowPoint capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) witness second row
  have reads := (divisionInputDomain_read_iff witness point bank.frame offset bank.row
    store).mp law
  have operands : RetryPaidOperandDomain capacity scalarWidth witness chronological
      (store.read (firstRetainedOperand base capacity scalarWidth empty params within odd
        nontrivial chronological)) := by
    rw [first_retained_operand_is_current]
    exact reads.2
  exact chronologicalIndex_positionForWindowIndex index ▸ operands


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
