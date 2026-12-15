/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.Agreement
import all QuantumAlg.Core.Execution.Circuit.ClassicalTag.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.PairedWitness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.StoredFrequency

/-! # One full paid pullback for source restriction and every pair of good branches -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution Sampling
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

variable {ctx : RuntimeCtx .quantum} {s : Nat} {services : ClassicalOracleModel}
  (window : WindowIndex (Nat.add s 4) → Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment) (R : Register)
  (fed : WindowStepState window (PairedExecutionReference s R))
  (indices : List (WindowIndex (Nat.add s 4))) {H : Type} [historyFinite : Fintype H]

private def RuntimePullbackAgreement (event : Store ctx → Bool)
    (pullback : Store ctx × (services.HiddenState × H) →
      Effect (ctx.register.prod (PairedExecutionReference s R))) : Prop :=
  let run := fedWindowSequence window environment (PairedExecutionReference s R) fed indices H
  let observed := recordEventEffect (ctx.register.prod (PairedExecutionReference s R)) event
  ∀ input : State ctx (PairedExecutionReference s R) (services.HiddenState × H),
    (run input).effectWeight (fun entry => observed entry.1) =
    input.effectWeight pullback

variable (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)

private def RuntimePairedStart : Prop :=
  ∀ reference : NormalizedVector R,
    FedSequenceAgrees window environment (PairedExecutionReference s R) fed indices H
      (windowBasisRecord (R := ctx.register) record basis
        (Geometry.bareState (Nat.add s 4)) reference)
      (pairedZeroRecord (ctx := ctx) (scalarWidth := s) record basis reference)

private def runtime_paired_observation (event : Store ctx → Bool)
    (back : PullsBack (fedWindowSequence window environment (PairedExecutionReference s R)
      fed indices H))
    (agrees : RuntimePairedStart window environment R fed indices record basis) :=
  let natural : WindowReferenceTrace environment (sequenceCode window indices) :=
    fun _ _ {_} _ state => Circuit.execute_forgetReferenceFrame_sameContext _ environment state
  let prove := (@paired_source_observation ctx services (Nat.add s 4) R H historyFinite).down
  let start := fun reference =>
    pairedZeroRecord (scalarWidth := s) record basis reference
  let erase := paired_zero_record_restriction (scalarWidth := s) record basis
  PLift.up (prove window environment fed indices record basis event
    (Geometry.bareState (Nat.add s 4)) start back agrees natural erase)

variable {Output : Register} (evaluate : Branch (Nat.add s 4) → Output.Index)
  (event : Branch (Nat.add s 4) → Bool) (good : Set (Branch (Nat.add s 4)))
  (read : Store ctx → Branch (Nat.add s 4))

private def RuntimePairTests {Mask : Type} [finite : Fintype Mask] : Type :=
  let consistent := @RuntimePullbackAgreement ctx s services window environment R fed indices
    H historyFinite (event ∘ read)
  @PaidPairTests _ (Nat.add s 4) ctx.register R Output Mask finite evaluate event record basis
    good consistent

private def runtime_paid_of_pair_tests
    (back : PullsBack (fedWindowSequence window environment (PairedExecutionReference s R)
      fed indices H))
    (agrees : RuntimePairedStart window environment R fed indices record basis)
    {Mask : Type} [finite : Fintype Mask]
    (tests : RuntimePairTests (Mask := Mask) window environment R fed indices record basis
      evaluate event good read) :=
  let observed := runtime_paired_observation window environment R fed indices record basis
    (event ∘ read) back agrees
  let consistent := @RuntimePullbackAgreement ctx s services window environment R fed indices
    H historyFinite (event ∘ read)
  PLift.up (@same_mask_paid_effect_from_pair_tests _ (Nat.add s 4) ctx.register R Output
    Mask finite evaluate event record basis good _ consistent observed.down tests)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
