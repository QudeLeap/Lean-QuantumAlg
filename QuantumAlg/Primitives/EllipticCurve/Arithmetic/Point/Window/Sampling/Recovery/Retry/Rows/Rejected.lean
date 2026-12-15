/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerifiedWeight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # Reject the precise actual accepted bit while retaining original paid input support. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset

noncomputable section

private lemma original_retry_false_record_positive
    {C : Type} [Fintype C] {R : Register}
    (state : ExecutionState C R) (read : C → Bool) (record : C)
    (positive : 0 < ((state.selectClassical read false).block record).mass) :
    0 < (state.block record).mass := by
  by_cases chosen : read record = false
  · simpa only [ExecutionState.selectClassical_block, ite_eq_left chosen] using positive
  · simp only [ExecutionState.selectClassical_block, ite_eq_right chosen,
      DensityOperator.zero_mass, lt_irrefl] at positive

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private def PaidRetryPrefix {History : Type} [Fintype History]
    (original : State (RetryContext base capacity scalarWidth empty)
      Reference (services.HiddenState × History)) : Prop :=
  ReadSupport original (retryBorrowedInput base capacity scalarWidth empty source)
      (Input.valid witness) ∧
    RetryPaidRows base capacity scalarWidth empty params within odd nontrivial witness original

-- The rejected-record proof transfers positivity to both retained support invariants.
private lemma paid_retry_prefix_on_false {History : Type} [Fintype History]
    (original : State (RetryContext base capacity scalarWidth empty)
      Reference (services.HiddenState × History))
    (admitted : PaidRetryPrefix base capacity scalarWidth empty params within odd
      nontrivial (services := services) (Reference := Reference) source witness original) :
    let ports := retryVerification base capacity scalarWidth empty
    let decision := Sampling.acceptedRead ports.accepted
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) source witness
      (original.selectClassical (fun entry => decision entry.1) false) := by
  intro ports decision
  unfold PaidRetryPrefix at admitted ⊢
  refine ⟨?_, ?_⟩
  · intro record positive
    exact admitted.1 record (original_retry_false_record_positive original
      (fun entry => decision entry.1) record positive)
  · unfold RetryPaidRows
    intro index record positive
    exact admitted.2 index record (original_retry_false_record_positive original
      (fun entry => decision entry.1) record positive)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
