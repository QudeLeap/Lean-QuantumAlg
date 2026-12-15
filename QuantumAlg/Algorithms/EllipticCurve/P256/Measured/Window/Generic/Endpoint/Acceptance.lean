/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Domain
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Retry.Scoped.VerifiedFloor
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Recovery.Contract
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Prefix

/-! # The reference-uniform success floor on the actual common P-256 run -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution EncodedBit PrimeFieldShortWeierstrass ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window Arithmetic.Point.Window.Sampling.Recovery
open Arithmetic.Point.Window.Query.Sparse.Source (ScopedOutputLaw)
open Arithmetic.Point.Window.Query.Sparse.Source.PreparedReset
open Arithmetic.P256.Point.Window.Sampling FiniteCyclicDLP.Canonical.Probability

noncomputable section

variable (I : DomainParameters.PublicKeyInstance) {R : Register}
  (environment : endpointModel.Environment)
  (supplied : OracleInput .empty endpointPre R)
  (valid : endpointDomain I supplied.caller.localState)

include valid in
private lemma endpoint_admitted :
    PositiveReadDomain (State.skip supplied.state) endpointInput (Input.valid
      (p256InputWitness I)) := by
  rintro ⟨store, hidden, ⟨⟩⟩ live
  exact endpoint_joint_valid I supplied valid (store, hidden)
    ((State.skip_block_mass_pos_iff supplied.state store hidden).mp live)

private lemma projected_point_mass {A B : Type} (joint : PMF (A × B)) (value : B) :
    (joint.map Prod.snd) value = joint.toOuterMeasure {pair | pair.2 = value} :=
  let direct := PMF.toOuterMeasure_apply_singleton (joint.map Prod.snd) value
  let mapped := PMF.toOuterMeasure_map_apply Prod.snd joint (fun y => y = value)
  Eq.trans (Eq.symm direct) mapped

private lemma accepted_output_mass {Caller Output : Type}
    (joint : PMF (Caller × Output)) (output : PMF Output)
    (marginal : joint.map Prod.snd = output)
    (accepts : Output → Prop) (wanted : Output) (correct : ∀ y, accepts y ↔ y = wanted)
    {floor : ℝ} (lower : ENNReal.ofReal floor ≤ output wanted) :
    ENNReal.ofReal floor ≤ joint.toOuterMeasure {pair | accepts pair.2} := by
  have same := congrArg (fun p : PMF Output => p wanted) marginal
  have bound := lower.trans_eq (Eq.trans same.symm (projected_point_mass joint wanted))
  exact bound.trans (joint.toOuterMeasure.mono fun pair hit => (correct pair.2).mpr hit)

private lemma accepted_probability
    (secret : SecretInput (ECDLP.Canonical.problem (p256InputWitness I).instanceData))
    (joint : PMF (Store endpointPre × endpointShape.Value)) (output : PMF endpointShape.Value)
    (marginal : joint.map Prod.snd = output)
    {floor : ℝ} (lower : SelectedOutputFloor (witness := p256InputWitness I) secret output floor) :
    ENNReal.ofReal floor ≤ joint.toOuterMeasure
      {pair | Recovery.AcceptedOutput I pair.2} := by
  let wanted : endpointShape.Value := .optionSome (CShape.wordOfNat 260 secret.secret.val)
  exact accepted_output_mass joint output marginal (Recovery.AcceptedOutput I) wanted
    (Recovery.acceptedOutput_iff_secret I secret) lower

include valid in
/-- One execution, including reset and output packaging, already meets the four-fifths bound. -/
private lemma endpoint_oneRound_of_law (law : ScopedOutputLaw) :
    let run := p256ScopedRetryRun endpointPre endpointEmpty .empty endpointInput 1
    ENNReal.ofReal (4 / 5 : ℝ) ≤
      (run.relationalDistribution environment supplied).toOuterMeasure
        {pair | Recovery.AcceptedOutput I pair.2} := by
  intro run
  let secret := SecretInput.ofKnownOrderProblem (ECDLP.Canonical.problem (Cascade.ecdlpInstance I))
  have marginal := AlgorithmRun.relationalDistribution_map_output run environment supplied
  have lower := p256_scoped_output_floor_of_law environment I secret law supplied
    (endpoint_admitted I supplied valid) 0 singleVerification
  exact accepted_probability I secret _ _ marginal lower

include valid in
/-- Every reference extension of a valid caller input satisfies the stronger three-round bound. -/
private lemma endpoint_threeRounds_of_law (law : ScopedOutputLaw) :
    ENNReal.ofReal (124 / 125 : ℝ) ≤
      (endpointRun.relationalDistribution environment supplied).toOuterMeasure
        {pair | Recovery.AcceptedOutput I pair.2} := by
  let secret := SecretInput.ofKnownOrderProblem (ECDLP.Canonical.problem (Cascade.ecdlpInstance I))
  let run := endpointRun
  have marginal := AlgorithmRun.relationalDistribution_map_output run environment supplied
  have lower := p256_scoped_output_floor_of_law environment I secret law supplied
    (endpoint_admitted I supplied valid) 2 tripleVerification
  exact accepted_probability I secret _ _ marginal lower

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
