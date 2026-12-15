/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Weighted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Loaded
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Factory.Prepared.RoundBound
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Continue a calibrated state from the recorded pure basis support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source Query.Sparse.Source.PreparedReset

private def ContinuationFloor {pre middle post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H]
    (environment : (StoredWordInput.model services).Environment)
    (state : State pre R (services.HiddenState × H))
    (first : Circuit (StoredWordInput.model services) pre middle)
    (tail : Circuit (StoredWordInput.model services) middle post)
    (observed : Store post → Effect (post.register.prod R)) (threshold : ℝ) : Prop :=
  ExecutionState.mass state * threshold ≤
    ((first.seq tail).execute environment R state).effectWeight
      (fun entry => observed entry.1)

private def LoadedContinuationBasis {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H]
    (state : State ctx R (services.HiddenState × H))
    (basis : Store ctx → ctx.register.Index) : Prop :=
  ∀ record label reference, label ≠ basis record.1 →
    (state.block record).matrix (label, reference) (label, reference) = 0

private lemma loaded_continuation_of_record_bounds {pre middle post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {R : Register} {H : Type} [Fintype H]
    (environment : (StoredWordInput.model services).Environment)
    (state : State pre R (services.HiddenState × H))
    (first : Circuit (StoredWordInput.model services) pre middle)
    (tail : Circuit (StoredWordInput.model services) middle post)
    (observed : Store post → Effect (post.register.prod R))
    (basis : Store middle → middle.register.Index) (payoff : Store middle → ℝ)
    (support : LoadedContinuationBasis (first.execute environment R state) basis)
    {threshold : ℝ} (weighted : RecordPayoffFloor (first.execute environment R state)
      Prod.fst payoff state.mass threshold)
    (born : Factory.Prepared.BasisContinuationBound tail environment
      (first.execute environment R state) observed basis payoff) :
    ContinuationFloor environment state first tail observed threshold := by
  let prepared := first.execute environment R state
  have bound := Factory.Prepared.observation_of_basis_bound tail environment prepared
    observed basis payoff support born
  change _ ≤ ((first.seq tail).execute environment R state).effectWeight
    (fun entry => observed entry.1)
  rw [storedWeight_seq first tail state observed]
  exact le_trans weighted bound


end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
