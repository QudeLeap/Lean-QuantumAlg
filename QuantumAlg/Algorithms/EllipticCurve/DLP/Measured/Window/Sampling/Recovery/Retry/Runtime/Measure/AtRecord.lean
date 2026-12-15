/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Factory.Prepared.RoundBound
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Output.MeasuredPayoff
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Born
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.AtPower

/-! # Lift the same-mask paid observation at each supported record to the entire input state -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery
open PreparedReset
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

attribute [local instance] Classical.decEq
attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

private def RuntimePaidAt {w s : Nat} {R : Register} (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (offset : CShape.Value (PointEquality.RawPointShape w))
    (weight : NormalizedVector R → ℝ) : Prop :=
  let problem := ECDLP.Canonical.problem witness.instanceData
  let power := (Window.Source.rawOffsetAffineData witness offset).1
  SameMaskPaidEffect (group_labels_at_generator_power (s + 4) problem power)
    (recoverableEvent (order := problem.order) (s + 4) secret.secret)
    (fun branch => branch ∈ actualAdmissibleBranches witness offset) weight

private lemma runtime_payoff_le {w s : Nat} {R : Register} (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (offset : CShape.Value (PointEquality.RawPointShape w))
    {weight : NormalizedVector R → ℝ} (paid : RuntimePaidAt witness secret offset weight)
    (reference : NormalizedVector R) :
    Factory.Prepared.calibratedPayoff witness offset ≤ weight reference := by
  obtain ⟨measured, matrix, same⟩ := paid
  exact (calibrated_payoff_of_retry_effect witness secret offset reference measured matrix).trans_eq
    (same reference)

variable {pre post : RuntimeCtx .quantum} {w s : Nat} {services : ClassicalOracleModel}
  {R : Register} {H : Type} [Fintype H]
  (windows : Circuit (StoredWordInput.model services) pre post)
  (environment : (StoredWordInput.model services).Environment)
  (witness : Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (observed : Store post → Effect (post.register.prod R))
  (basisAt : Store pre → pre.register.Index)
  (raw : CInputRef pre (PointEquality.RawPointShape w))
  (loaded : State pre R (services.HiddenState × H))

private def RuntimePaidRecords : Prop :=
  FirstWindowLargeOrder witness →
  ∀ record, 0 < (loaded.block record).mass →
    Window.Source.rawOffsetDomain witness (record.1.read raw) →
    RuntimePaidAt witness secret (record.1.read raw) (fun reference : NormalizedVector R =>
      (windows.effectPullback environment R (fun entry => observed entry.1) record).weight
        (Factory.Prepared.pureBasisDensity basisAt record.1 reference))

private lemma runtime_continuation_bound
    (legal : ReadSupport loaded raw (Window.Source.rawOffsetDomain witness))
    (large : FirstWindowLargeOrder witness)
    (bound : RuntimePaidRecords windows environment witness secret observed basisAt raw loaded) :
    Factory.Prepared.BasisContinuationBound windows environment loaded observed basisAt
      (fun store => Factory.Prepared.calibratedPayoff witness (store.read raw)) := by
  intro record positive reference
  exact runtime_payoff_le witness secret _ (bound large record positive (legal record positive))
    reference

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
