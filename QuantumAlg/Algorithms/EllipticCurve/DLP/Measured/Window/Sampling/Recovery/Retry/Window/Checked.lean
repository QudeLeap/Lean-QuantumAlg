/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Distribution
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Lower
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Rounds
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Support

/-! # The same-mask first round and the paid retry prefixes give the checked output law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution (OracleInput)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open Query.Sparse.Source.PreparedReset (PositiveReadDomain FirstWindowLargeOrder)

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute Circuit.pathFintype

variable (w s : Nat) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel}
  (environment : (EncodedBit.StoredWordInput.model services).Environment)
  {R : Register} (entry : OracleInput services (sparseRoundBase w s) R)
  (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
  (valid : PositiveReadDomain (Execution.State.skip entry.state) (sparseRoundInput w s)
    (ClassicalRoutines.EllipticCurve.Input.valid witness))
  (large : FirstWindowLargeOrder witness)
  (modulus : @AffineFieldMatches w s params witness)

include valid large modulus in
private lemma sparse_scoped_checked_of_born
    (born : @SparseRoundBorn w s params within odd nontrivial services witness
      (SecretInput.ofKnownOrderProblem (ECDLP.Canonical.problem witness.instanceData))
      environment R Unit inferInstance (Execution.State.skip entry.state))
    (count : Nat) {threshold : ℝ} (bounded : threshold ≤ 1)
    (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    VerifiedSparseOutput witness (sparse_scoped_distribution w s params within odd nontrivial
      environment entry count) count threshold := by
  let base := sparseRoundBase w s
  let source := sparseRoundInput w s
  let empty := sparseRoundEmpty w s
  let start := Execution.State.skip entry.state
  let verified := @sparse_scoped_output_support base w s empty params within odd nontrivial
    services R environment source witness entry valid large count
  let data := SecretInput.ofKnownOrderProblem (ECDLP.Canonical.problem witness.instanceData)
  let first := @sparseVerifiedFirstRound_floor w s params within odd nontrivial services witness
    data environment R Unit inferInstance start valid large threshold lower born
  let pending := @sparse_paid_verified_rounds base w s empty params within odd nontrivial
    services R environment source witness data modulus large threshold lower
  let miss := @sparse_scoped_rounds base w s empty params within odd nontrivial
    services R environment source witness entry valid large count threshold bounded first pending
  exact And.intro verified miss

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
