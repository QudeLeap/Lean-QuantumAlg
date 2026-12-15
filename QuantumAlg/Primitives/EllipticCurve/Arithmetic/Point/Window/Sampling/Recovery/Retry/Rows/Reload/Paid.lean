/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Reload.Protection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.RetryPlacement

/-! # The actual same-bank reload preserves every original paid table row. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Sampling.Recovery ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  {services : ClassicalOracleModel} {Reference : Register}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private lemma actual_retry_load_keeps_paid_rows
    {History : Type} [Fintype History]
    (failed : State (RetryContext base capacity scalarWidth empty)
      Reference (services.HiddenState × History))
    (initialized : ReadSupport failed (retryBorrowedInput base capacity scalarWidth empty input)
      (Input.valid witness))
    (carried : RetryPaidRows base capacity scalarWidth empty params within odd nontrivial
      witness failed) :
    RetryPaidRows base capacity scalarWidth empty params within odd nontrivial witness
      ((retryLoad base capacity scalarWidth empty services input).execute
        environment Reference failed) := by
  intro index
  let bank := retryOwnedBank base capacity scalarWidth empty
  let layout := Factory.Prepared.layout capacity
  let physical := retryPhysicalWires base capacity scalarWidth empty
  let position := actual_retry_offset_placement base capacity scalarWidth empty
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let raw := retryRawWrite base capacity scalarWidth empty
  let scratch := retryResetResult base capacity scalarWidth empty
  let row := retryPaidTableOperand base capacity scalarWidth empty params within odd
    nontrivial index
  let valid := RetryPaidOperandDomain capacity scalarWidth witness index
  let same := retry_reload_protects_original_paid_rows base capacity scalarWidth empty params
    within odd nontrivial index
  exact restart_keeps_borrowed environment row valid bank layout physical
    position.1 position.2.down witness borrowed raw scratch same.1 same.2
    Reference failed initialized (carried index)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
