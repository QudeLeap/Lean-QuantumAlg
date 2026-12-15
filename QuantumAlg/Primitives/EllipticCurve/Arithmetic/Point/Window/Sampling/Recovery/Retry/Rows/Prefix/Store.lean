/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.Interpret.Laws
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Rejected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.BranchStoreSupport

/-! # The original paid-prefix invariant expressed as a single physical Store predicate. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling ClassicalRoutines.EllipticCurve

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {Reference : Register}
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

-- The predicate elaborates the full retained retry context.
private def original_paid_prefix_store
    (store : Store (RetryContext base capacity scalarWidth empty)) : Prop :=
  Input.valid witness (store.read (retryBorrowedInput base capacity scalarWidth empty input)) ∧
    ∀ row, RetryPaidOperandDomain capacity scalarWidth witness row
      (store.read (retryPaidTableOperand base capacity scalarWidth empty params within odd
        nontrivial row))

-- Both directions compare support in that full retry context.
private lemma original_paid_prefix_as_store_support
    {History : Type} [Fintype History]
    (state : State (RetryContext base capacity scalarWidth empty) Reference
      (services.HiddenState × History)) :
    PaidRetryPrefix base capacity scalarWidth empty params within odd nontrivial
      (services := services) (Reference := Reference) input witness state ↔
    SupportedStores state
      (original_paid_prefix_store base capacity scalarWidth empty params within odd nontrivial
        input witness) := by
  constructor
  · intro support record positive
    exact ⟨support.1 record positive, fun row => support.2 row record positive⟩
  · intro support
    exact ⟨fun record positive => (support record positive).1,
      fun row record positive => (support record positive).2 row⟩


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
