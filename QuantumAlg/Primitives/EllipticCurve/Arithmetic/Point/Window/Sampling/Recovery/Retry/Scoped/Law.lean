/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Attempt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range
import all QuantumAlg.Core.Execution.Instrument.Comparison.Conditional
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Comparison
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Prefix

/-! # The physical word queries preserve the full sparse checked result and its original store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (source : CInputRef base (Input.shape capacity scalarWidth))

variable (environment : (StoredWordInput.model services).Environment)

private abbrev sparseReflection := Reflection.Sparse.fastProgram params within

private lemma scoped_opening_sameStore :
    sameAttemptStore services environment
      (scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
        services (sparseReflection capacity params within) source)
      (sparseVerifiedFirstRound base capacity scalarWidth empty params within odd nontrivial
        services source) :=
  first_verified_sameStore base capacity scalarWidth empty params within odd nontrivial
    services (sparseReflection capacity params within) source environment

private lemma scoped_pending_sameStore :
    sameAttemptStore services environment
      (scopedLaterRound base capacity scalarWidth empty params within odd nontrivial
        services (sparseReflection capacity params within) source)
      (sparseLaterRound base capacity scalarWidth empty params within odd nontrivial
        services source) :=
  Circuit.SameOutcomes.ifBitStore environment (retryAccepted base capacity scalarWidth empty)
    (Circuit.SameOutcomes.reflStore environment
      (Circuit.id (model := StoredWordInput.model services) (allowAllocation := true)
        (RetryContext base capacity scalarWidth empty)))
    (paid_retry_sameStore base capacity scalarWidth empty params within odd nontrivial
      services (sparseReflection capacity params within) source environment)

/-- The comparison keeps the guard on every pending attempt, even after a prior success. -/
private lemma scoped_positive_sameStore (later : Nat) :
    sameAttemptStore services environment
      (scopedPositiveRetry base capacity scalarWidth empty params within odd nontrivial
        services (sparseReflection capacity params within) source later).code
      (sparsePositiveRetryRun base capacity scalarWidth empty params within odd nontrivial
        services source later).code := by
  let step := scopedLaterRound base capacity scalarWidth empty params within odd nontrivial
    services (sparseReflection capacity params within) source
  let old := sparseLaterRound base capacity scalarWidth empty params within odd nontrivial
    services source
  let tail := actualRetryTail base capacity scalarWidth empty (services := services)
  have first := scoped_opening_sameStore base capacity scalarWidth empty params within odd
    nontrivial services source environment
  have paid := scoped_pending_sameStore base capacity scalarWidth empty params within odd
    nontrivial services source environment
  have repeated := Circuit.forRange_sameStore environment later (fun _ => step)
    (fun _ => old) (fun _ => paid)
  exact Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.seqStore environment first repeated)
    (Circuit.SameOutcomes.reflStore environment tail)

private lemma scoped_sparse_law {R : Register} (input : OracleInput services base R)
    (later : Nat) :
    (scopedPositiveRetry base capacity scalarWidth empty params within odd nontrivial
      services (sparseReflection capacity params within) source later).outputDistribution
        environment input =
      (sparsePositiveRetryRun base capacity scalarWidth empty params within odd nontrivial
        services source later).outputDistribution environment input := by
  let actual := scopedPositiveRetry base capacity scalarWidth empty params within odd nontrivial
    services (sparseReflection capacity params within) source later
  let original := sparsePositiveRetryRun base capacity scalarWidth empty params within odd
    nontrivial services source later
  have joint := AlgorithmRun.relationalDistribution_eq_of_sameStore actual original environment
    (scoped_positive_sameStore base capacity scalarWidth empty params within odd nontrivial
      services source environment later) rfl input
  refine (AlgorithmRun.relationalDistribution_map_output actual environment input).symm.trans ?_
  rw [joint]
  exact AlgorithmRun.relationalDistribution_map_output original environment input

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
