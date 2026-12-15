/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Failure
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Residual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Empty.Distribution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.State

/-! # Read the exact failure mass of the scoped attempts after cleanup -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel}
  (reflection : WindowReflection capacity)
  (environment : (StoredWordInput.model services).Environment) {R : Register}
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (input : OracleInput services base R)

/-- Cleanup preserves the failure flag and the final checked read exposes exactly that mass. -/
private lemma scoped_retry_none_mass (later : Nat) :
    let first := scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    let paid := scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    let flag := retryAccepted base capacity scalarWidth empty
    let run := scopedRetryRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source (later + 1)
    run.outputDistribution environment input .optionNone = ENNReal.ofReal
      (supportedRejectedMass (State.skip input.state) first (.ifBit flag (.id _) paid)
        environment (fun store => (store.read flag).toBool) later) := by
  intro first paid flag run
  exact checked_retry_none_mass first paid (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty)
    (retryVerification base capacity scalarWidth empty) environment input later


/-- The opening and every paid continuation must meet the same floor on the actual
rejected mass. The supplied invariant must hold initially and survive each sticky attempt. -/
private abbrev ScopedRoundFloors (floor : ℝ)
    (invariant : PrefixInvariant (model := StoredWordInput.model services)
      (RetryContext base capacity scalarWidth empty) R) : Prop :=
  CheckedRoundFloors (model := StoredWordInput.model services) (State.skip input.state)
    (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
      services reflection source)
    (scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
      services reflection source)
    environment (retryAccepted base capacity scalarWidth empty) floor invariant

/-- The actual empty result has probability one at zero attempts. At every positive count
it is bounded by the geometric failure estimate for the supported rejected prefixes. -/
private lemma scoped_retry_failure_bound (count : Nat) (floor : ℝ) (bounded : floor ≤ 1)
    (invariant : PrefixInvariant (model := StoredWordInput.model services)
      (RetryContext base capacity scalarWidth empty) R)
    (steps : ScopedRoundFloors base capacity scalarWidth empty params within odd nontrivial
      reflection environment source input floor invariant) :
    let run := scopedRetryRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source count
    run.outputDistribution environment input .optionNone ≤
      ENNReal.ofReal ((1 - floor) ^ count) := by
  cases count with
  | zero =>
    rw [pow_zero, ENNReal.ofReal_one]
    exact (original_empty_retry_none services base scalarWidth environment input).le
  | succ later =>
    let first := scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    let paid := scopedPaidRetry base capacity scalarWidth empty params within odd nontrivial
      services reflection source
    exact checked_retry_residual first paid (Factory.Prepared.layout capacity)
      (retryPhysicalWires base capacity scalarWidth empty)
      (retryResetResult base capacity scalarWidth empty)
      (retryVerification base capacity scalarWidth empty) environment input later floor bounded
      invariant steps


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
