/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Store
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ReadProtection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.IndexEquality
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # All five actual verifier destinations are disjoint from the carried paid row. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma verification_keys_avoid_previous_read
    {ctx : RuntimeCtx .quantum} {capacity scalarWidth : Nat} {shape : CShape}
    (read : CInputRef ctx shape) {key : StorageKey}
    (allocated : key ∈ (verificationPorts ctx capacity scalarWidth).keys) :
    key ∉ read.storageKeys := by
  let shapes := verificationShapes capacity scalarWidth
  let cells := RetainedCells.references ctx shapes
  change key ∈ (verificationPortsOfCells cells).keys at allocated
  rw [verificationPorts_keys cells] at allocated
  intro prior
  exact List.disjoint_left.mp (RetainedCells.references_keys_disjoint_base ctx shapes)
    allocated (CInputRef.storageKeys_subset_context read prior)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

-- The proof aligns read keys across measurement and allocation.
private lemma retry_verifier_keys_avoid_original_paid_operand
    (row : WindowIndex (Nat.add scalarWidth 4)) {key : StorageKey}
    (allocated : key ∈ (retryVerification base capacity scalarWidth empty).keys) :
    key ∉ (retryPaidTableOperand base capacity scalarWidth empty params within odd
      nontrivial row).storageKeys := by
  let position := positionForWindowIndex row
  let prepared := preparedRetryOperandRead base capacity scalarWidth empty params within odd
    nontrivial position
  let read : CInputRef (retryPrefix base capacity scalarWidth empty)
      (divisionOperandShape capacity) :=
    MeasurementCells.liftInput 2 prepared (retryPositionsCount scalarWidth)
  let same := retry_operand_at_chronological_index base capacity scalarWidth empty params within
    odd nontrivial row
  let keys := retry_operands_measurement_keys base capacity scalarWidth empty params within odd
    nontrivial position
  have move := (congrArg (fun original => original.storageKeys) same).symm.trans keys
  rw [move]
  exact verification_keys_avoid_previous_read read allocated

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
