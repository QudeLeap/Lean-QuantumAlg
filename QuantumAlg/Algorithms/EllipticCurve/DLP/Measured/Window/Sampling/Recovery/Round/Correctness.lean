/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Quarter
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Factory.Prepared.RoundBound
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Support

/-! # Paid sparse round support and the internal same-mask probability bound -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open Query.Sparse.Source.PreparedReset

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) (services : ClassicalOracleModel)

private lemma sparseRoundSampling_shape
    (input : CInputRef base (Input.shape capacity scalarWidth)) :
    sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial services
      input =
    (Factory.Prepared.code base capacity scalarWidth (SmallOrder.Preparation.windowBaseCount
      scalarWidth) empty services input).seq
      ((reserveWindowResults base capacity scalarWidth empty services).seq
        (sparseMeasuredWindows base capacity scalarWidth empty params within odd nontrivial
          services)) :=
  rfl

private lemma sparseVerifiedFirstRound_shape
    (input : CInputRef base (Input.shape capacity scalarWidth)) :
    sparseVerifiedFirstRound base capacity scalarWidth empty params within odd nontrivial services
      input =
    (sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial services
      input).seq (Sampling.verifyRetainedOutcomes services
        (originalRetainedRead base capacity scalarWidth empty input)
        (roundResults base capacity scalarWidth empty)) :=
  rfl

section BorrowedSamplingSupport

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable
    (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)

private def SparseRoundSamplingReadSupport : Prop :=
  let sample := sparseRoundSampling base capacity scalarWidth empty params within odd
    nontrivial services input
  let carried := originalRetainedRead base capacity scalarWidth empty input
  InputSupportAfter environment state carried (Input.valid witness) sample

private def loaded_sparse_schedule_preserves_input :=
  let retained := paidRetainedState base capacity scalarWidth empty services input environment
    Reference state
  let legalRead := paid_retained_original_input_support base capacity scalarWidth empty services
    witness input environment Reference state valid large
  let modulus : ModulusSpec capacity := witness.curve.field
  let windowRead := scheduled_borrowed_input_support base capacity scalarWidth empty params
    within odd nontrivial environment modulus input (Input.valid witness)
  PLift.up (windowRead Reference _ retained legalRead)

include valid large in
private lemma sparse_round_sampling_input_support :
    SparseRoundSamplingReadSupport base capacity scalarWidth empty params within odd
      nontrivial services witness input environment Reference state := by
  let prepared := Factory.Prepared.code base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty services input
  let reserve := reserveWindowResults base capacity scalarWidth empty services
  let measure := sparseMeasuredWindows base capacity scalarWidth empty params within odd
    nontrivial services
  let carried := originalRetainedRead base capacity scalarWidth empty input
  let read := loaded_sparse_schedule_preserves_input base capacity scalarWidth empty params
    within odd nontrivial services witness input environment Reference state valid large
  let composed := input_support_seq_three prepared reserve measure environment state carried
    (Input.valid witness) read.down
  let layout := sparseRoundSampling_shape base capacity scalarWidth empty params within odd
    nontrivial services input
  exact (congrArg (InputSupportAfter environment state carried
    (Input.valid witness)) layout).mpr composed

end BorrowedSamplingSupport

end

noncomputable section

private abbrev sparseRoundBase (capacity scalarWidth : Nat) :=
  Input.Context.pre .quantum capacity scalarWidth

private abbrev sparseRoundEmpty (capacity scalarWidth : Nat) :=
  Input.Context.quantumWires .quantum capacity scalarWidth

private abbrev sparseRoundInput (capacity scalarWidth : Nat) :=
  Input.Context.reference .quantum capacity scalarWidth

private def SparseRoundBorn (capacity scalarWidth : Nat)
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (Call.Control.model services).Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (sparseRoundBase capacity scalarWidth) Reference
      (services.HiddenState × History)) : Prop :=
  let base := sparseRoundBase capacity scalarWidth
  let empty := sparseRoundEmpty capacity scalarWidth
  let continuation := sparseMeasuredContinuation base capacity scalarWidth empty params
    within odd nontrivial services
  let results := roundResults base capacity scalarWidth empty
  Factory.Prepared.CanonicalSameMaskBorn witness secret environment state continuation
    (sparseRecoveryEffect secret.secret results)

private def VerifiedMassFloor (threshold : ℝ) {base post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    (code : Circuit (Call.Control.model services) base post)
    (observed : Store post → Effect (post.register.prod Reference)) : Prop :=
  state.mass * threshold ≤
    (code.execute environment Reference state).effectWeight (fun entry => observed entry.1)

private lemma floor_through_verification {threshold : ℝ}
    {base sampled post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    (first : Circuit (Call.Control.model services) base sampled)
    (verify : Circuit (Call.Control.model services) sampled post)
    (recoverable : Store sampled → Effect (sampled.register.prod Reference))
    (accepted : Store post → Effect (post.register.prod Reference))
    (floor : VerifiedMassFloor threshold environment state first recoverable)
    (inclusion :
      let returned := first.execute environment Reference state
      returned.effectWeight (fun entry => recoverable entry.1) ≤
        (verify.execute environment Reference returned).effectWeight (fun entry =>
          accepted entry.1)) :
    VerifiedMassFloor threshold environment state (first.seq verify) accepted := by
  unfold VerifiedMassFloor
  rw [Factory.Prepared.continuation_store_effectWeight first verify environment state accepted]
  exact floor.trans inclusion


/-- Every calibrated bound for the witnessed order survives the actual first verifier. -/
private lemma sparseVerifiedFirstRound_floor (capacity scalarWidth : Nat)
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (Call.Control.model services).Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (sparseRoundBase capacity scalarWidth) Reference
      (services.HiddenState × History))
    (valid : PositiveReadDomain state (sparseRoundInput capacity scalarWidth) (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    {threshold : ℝ} (bound : threshold ≤ Factory.Prepared.calibratedPaidMean witness)
    (born : SparseRoundBorn capacity scalarWidth params within odd nontrivial services witness
      secret environment state) :
    let base := sparseRoundBase capacity scalarWidth
    let empty := sparseRoundEmpty capacity scalarWidth
    let input := sparseRoundInput capacity scalarWidth
    let code := sparseVerifiedFirstRound base capacity scalarWidth empty params within odd
      nontrivial services input
    let ports := Sampling.verificationPorts
      (chronologicalRetainedContext base capacity scalarWidth empty) capacity scalarWidth
    VerifiedMassFloor threshold environment state code
      (sparseVerificationEffect ports.accepted) := by
  intro base empty input code ports
  let observed := sparseVerificationEffect (Reference := Reference) ports.accepted
  let continuation := sparseMeasuredContinuation base capacity scalarWidth empty params within odd
    nontrivial services
  let sample := sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial
    services input
  let results := roundResults base capacity scalarWidth empty
  let borrowed := originalRetainedRead base capacity scalarWidth empty input
  let verify := Sampling.verifyRetainedOutcomes services borrowed results
  let recovered := sparseRecoveryEffect (Reference := Reference) secret.secret results
  have lower := Factory.Prepared.canonical_continuation_floor witness secret environment state
    continuation recovered valid large bound born
  have support := sparse_round_sampling_input_support base capacity scalarWidth empty params
    within odd nontrivial services witness input environment Reference state valid large
  have checked := Sampling.verifyRetainedOutcomes_weight_le witness secret borrowed results
    environment (sample.execute environment Reference state) support
  have layout := sparseVerifiedFirstRound_shape base capacity scalarWidth empty params within odd
    nontrivial services input
  let paid := floor_through_verification (threshold := threshold) environment state sample
    verify recovered observed lower checked
  exact (congrArg (fun run => VerifiedMassFloor threshold environment state run observed)
    layout).mpr paid

/-- The actual sparse first round verifies at least a quarter of the input mass after W1. -/
private lemma sparseVerifiedFirstRound_quarter (capacity scalarWidth : Nat)
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (Call.Control.model services).Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (sparseRoundBase capacity scalarWidth) Reference
      (services.HiddenState × History))
    (valid : PositiveReadDomain state (sparseRoundInput capacity scalarWidth) (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (born : SparseRoundBorn capacity scalarWidth params within odd nontrivial services witness
      secret environment state) :
    let base := sparseRoundBase capacity scalarWidth
    let empty := sparseRoundEmpty capacity scalarWidth
    let input := sparseRoundInput capacity scalarWidth
    let code := sparseVerifiedFirstRound base capacity scalarWidth empty params within odd
      nontrivial services input
    let ports := Sampling.verificationPorts
      (chronologicalRetainedContext base capacity scalarWidth empty) capacity scalarWidth
    QuarterBound environment state code (sparseVerificationEffect ports.accepted) :=
  sparseVerifiedFirstRound_floor capacity scalarWidth params within odd nontrivial services
    witness secret environment state valid large
    (Factory.Prepared.calibratedPayoff_paid_quarter witness large) born

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
