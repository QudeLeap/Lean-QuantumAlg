/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Certified
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Support
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run

/-! # Correctness of every nonempty P-256 result -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

open Execution (OracleInput)
open PrimeFieldShortWeierstrass ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window Arithmetic.Point.Window.Sampling.Recovery
open Arithmetic.Point.Window.Query.Sparse.Source (sparse_scoped_output_support
  scopedRetryRun sparseReflection
  certified_stored_word_eq_secret)
open Arithmetic.Point.Window.Query.Sparse.Source.PreparedReset (PositiveReadDomain)
open Arithmetic.P256.Point.Window.Sampling (p256ScopedRetryRun p256_width p256_odd p256_nontrivial)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (empty : RuntimeCtx.quantumWires base = List.nil)
  {services : ClassicalOracleModel} {R : Register}
  (environment : (EncodedBit.StoredWordInput.model services).Environment)
  (source : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape 256 256))
  (input : OracleInput services base R)
  (witness : ClassicalRoutines.EllipticCurve.Input.Witness 256 256)

private lemma selected_run_eq (count : Nat) :
    p256ScopedRetryRun base empty services source count =
      scopedRetryRun base 256 256 empty Arithmetic.P256.SparseInstance.parameters
        p256_width p256_odd p256_nontrivial services
        (sparseReflection 256 Arithmetic.P256.SparseInstance.parameters p256_width) source count :=
  rfl

/-- No positive number of attempts can return an incorrect scalar. A failed check
may only lead to a retry or the empty result. -/
lemma selected_wrong_probability_zero
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (legal : PositiveReadDomain (Execution.State.skip input.state) source
      (ClassicalRoutines.EllipticCurve.Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff 256)
    (later : Nat) (value : (CShape.unsignedWord 260).Value)
    (different : value ≠ CShape.wordOfNat 260 secret.secret.val) :
    (p256ScopedRetryRun base empty services source (later + 1)).outputDistribution
      environment input (.optionSome value) = 0 := by
  rw [selected_run_eq]
  by_contra nonzero
  have checked := @sparse_scoped_output_support base 256 256 empty
    Arithmetic.P256.SparseInstance.parameters p256_width p256_odd p256_nontrivial services R
    environment source witness input legal large (later + 1)
    (.optionSome value) ((PMF.mem_support_iff _ _).mpr nonzero)
  exact different (certified_stored_word_eq_secret witness secret value checked)

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
