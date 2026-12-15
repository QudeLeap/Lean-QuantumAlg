/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Certified
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Checked
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Failure

/-! # Verified stored outputs of the scoped retry program at arbitrary capacities -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling.Recovery PreparedReset FiniteCyclicDLP.Canonical.Probability

attribute [local irreducible] Circuit.execute Circuit.pathFintype AlgorithmRun.outputDistribution

private lemma certified_pure_none {w s : Nat} (witness : Input.Witness w s)
    (observed : PMF (CShape.option (.unsignedWord (s + 4))).Value)
    (law : observed = PMF.pure .optionNone) :
    ∀ value ∈ observed.support, CertifiedRetryOutput witness value := by
  subst observed
  intro value live
  have same : value = .optionNone := by simpa using live
  subst value
  trivial

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  {services : ClassicalOracleModel}
  (reflection : WindowReflection capacity)
  (environment : (StoredWordInput.model services).Environment) {R : Register}
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (input : OracleInput services base R) (witness : Input.Witness capacity scalarWidth)

/-- The checked bit and candidate survive exactly the same cleanup at every retry count. -/
private lemma scoped_retry_certified_output (count : Nat)
    (opening : CheckedAttemptSupport environment
      (retryBorrowedInput base capacity scalarWidth empty source)
      (retryVerification base capacity scalarWidth empty) witness (State.skip input.state)
      (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
        services reflection source))
    (advance : ∀ (reference : Register) (history : Type) [Fintype history]
      (before : State (RetryContext base capacity scalarWidth empty)
        reference (services.HiddenState × history)),
      ReadSupport before (retryBorrowedInput base capacity scalarWidth empty source)
        (Input.valid witness) →
      CheckedAttemptSupport environment (retryBorrowedInput base capacity scalarWidth empty source)
        (retryVerification base capacity scalarWidth empty) witness before
        (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
          services reflection source)) :
    let run := scopedRetryRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source count
    ∀ value ∈ (run.outputDistribution environment input).support,
      CertifiedRetryOutput witness value := by
  cases count with
  | zero =>
    exact certified_pure_none witness _
      (emptyRetryRun_distribution services base scalarWidth environment input)
  | succ later =>
    exact checked_positive_support environment
      (retryBorrowedInput base capacity scalarWidth empty source)
      (retryVerification base capacity scalarWidth empty) witness
      (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
        services reflection source)
      (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
        services reflection source)
      (Factory.Prepared.layout capacity) (retryPhysicalWires base capacity scalarWidth empty)
      (retryResetResult base capacity scalarWidth empty) later input opening advance

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
