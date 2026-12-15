/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Law
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.Original.Retry.Records

/-! # The retained sparse program returns only verified answers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling Sampling.Recovery Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute Circuit.pathFintype Circuit.Path

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} {R : Register}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape w s))
  (witness : Input.Witness w s)

private lemma checked_attempt_of_same_store {pre live : RuntimeCtx .quantum}
    (read : CInputRef live (Input.shape w s)) (ports : VerificationPorts live w s)
    {actual prior : Circuit (StoredWordInput.model services) pre live}
    (same : Circuit.SameOutcomes environment (left := actual) (right := prior) (fun _ => ())
      (fun _ => ()))
    {H : Type} [Fintype H] (state : State pre R (services.HiddenState × H))
    (valid : CheckedAttemptSupport environment read ports witness state prior) :
    CheckedAttemptSupport environment read ports witness state actual :=
  ⟨same_store_read_support same state read (Input.valid witness) valid.1,
    same_store_read_support same state (verifiedCandidateRead ports)
      (CertifiedCandidate witness) valid.2⟩

private lemma sparse_scoped_output_support
    (entry : OracleInput services base R)
    (valid : PositiveReadDomain (State.skip entry.state) input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) (count : Nat) :
    let run := scopedRetryRun base w s empty params within odd nontrivial services
      (sparseReflection w params within) input count
    ∀ value ∈ (run.outputDistribution environment entry).support,
      CertifiedRetryOutput witness value := by
  let reflection := sparseReflection w params within
  let first := scoped_opening_sameStore base w s empty params within odd nontrivial services
    input environment
  let paid := paid_retry_sameStore base w s empty params within odd nontrivial services
    reflection input environment
  let start := State.skip entry.state
  let opened := opening_window_records base w s empty params within odd nontrivial environment
    input witness start valid large
  refine scoped_retry_certified_output base w s empty params within odd nontrivial reflection
    environment input entry witness count ?_ ?_
  · exact checked_attempt_of_same_store w s environment witness
      (retryBorrowedInput base w s empty input) (retryVerification base w s empty)
      first start opened
  · intro reference history finite state ready
    let checked := pending_window_records base w s empty params within odd nontrivial
      environment input witness state ready
    exact checked_attempt_of_same_store w s environment witness
      (retryBorrowedInput base w s empty input) (retryVerification base w s empty)
      paid state checked

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
