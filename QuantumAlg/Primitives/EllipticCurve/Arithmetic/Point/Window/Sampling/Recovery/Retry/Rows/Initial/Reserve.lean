/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Circuit.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.VerifierKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.VerifierFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Initial.Operand
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput

/-! # The first literal verifier reservation retains all original paid table operands. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  {History : Type} [historyFinite : Fintype History]
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private abbrev original_verifier_reservation :
    Circuit (StoredWordInput.model services)
      (retryPrefix base capacity scalarWidth empty)
      (RetryContext base capacity scalarWidth empty) :=
  RetainedCells.allocate (model := StoredWordInput.model services)
    (retryPrefix base capacity scalarWidth empty) (verificationShapes capacity scalarWidth)

-- The actual reservation extends the sampled state and aligns its paid-prefix invariant.
private lemma retry_original_reservation_supplies_paid_prefix
    (sampled : State (retryPrefix base capacity scalarWidth empty) Reference
      (services.HiddenState × History))
    (legal : ReadSupport sampled (originalRetainedRead base capacity scalarWidth empty input)
      (Input.valid witness))
    (rows : ∀ row, ReadSupport sampled
      (firstRetainedOperand base capacity scalarWidth empty params within odd nontrivial row)
      (RetryPaidOperandDomain capacity scalarWidth witness row)) :
    let reserve := original_verifier_reservation base capacity scalarWidth empty
      (services := services)
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (reserve.execute environment Reference sampled) := by
  intro reserve
  unfold PaidRetryPrefix RetryPaidRows
  let shapes := verificationShapes capacity scalarWidth
  let carried := originalRetainedRead base capacity scalarWidth empty input
  refine ⟨reserve_input_support shapes environment sampled carried (Input.valid witness) legal, ?_⟩
  intro row
  let observed := firstRetainedOperand base capacity scalarWidth empty params within odd
    nontrivial row
  let allowed := RetryPaidOperandDomain capacity scalarWidth witness row
  let lifted := reserve_input_support shapes environment sampled observed allowed (rows row)
  let same := retry_operand_is_retained base capacity scalarWidth empty params within
    odd nontrivial row
  let returned := reserve.execute environment Reference sampled
  exact (congrArg (fun read => ReadSupport returned read allowed) same).mp lifted

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
