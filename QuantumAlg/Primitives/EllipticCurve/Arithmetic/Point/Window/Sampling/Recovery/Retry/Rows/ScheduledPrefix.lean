/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Schedule

/-! # The full original window schedule retains the entire paid prefix. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)
  (state : State (RetryContext base capacity scalarWidth empty) Reference
    (services.HiddenState × History))

-- The scheduled execution reuses the paid-prefix law at every measured window.
private lemma retry_original_schedule_preserves_paid_prefix
    (admitted : PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness state) :
    let windows := sequenceCode
      (retryWindow base capacity scalarWidth empty params within odd nontrivial services)
      (schedule (Nat.add scalarWidth 4))
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness
      (windows.execute environment Reference state) := by
  intro windows
  unfold PaidRetryPrefix at admitted ⊢
  let sourceKeep := retry_windows_keep_borrowed base capacity scalarWidth empty params within
    odd nontrivial environment witness.curve.field input (Input.valid witness)
  refine ⟨sourceKeep Reference History state admitted.1, ?_⟩
  intro row
  let rowKeep := retry_original_schedule_keeps_paid_operand base capacity scalarWidth empty params
    within odd nontrivial environment witness row witness.curve.field
  exact rowKeep Reference History state (admitted.2 row)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
