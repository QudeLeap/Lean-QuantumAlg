/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Single

/-! # The observed paid weight is the weight of the original, unprojected test record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery
open PreparedReset
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

open QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

variable {ctx : RuntimeCtx .quantum} {w s : Nat} {services : ClassicalOracleModel}
  (window : WindowIndex (Nat.add s 4) → Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment) (R : Register)
  (fed : WindowStepState window (PairedExecutionReference s R))
  (indices : List (WindowIndex (Nat.add s 4))) {H : Type} [historyFinite : Fintype H]

private def RuntimeBack : Prop :=
  PullsBack (fedWindowSequence window environment (PairedExecutionReference s R)
    fed indices H)

private def runtime_observation_weight
    (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)
    (results : BitPosition (Nat.add s 4) → CWriteRef ctx (.finite 2))
    {order : Nat} (secret : ZMod order) :=
  runtimePureWeight (sequenceCode window indices) environment R
    (recoverableOutcomeEvent secret results) record basis

variable (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)
  (results : BitPosition (Nat.add s 4) → CWriteRef ctx (.finite 2))
  (witness : Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (offset : CShape.Value (PointEquality.RawPointShape w))

private def RuntimeExactAt : Prop :=
  RuntimePaidAt witness secret offset
    (runtime_observation_weight window environment R indices record basis results secret.secret)

private lemma runtime_exact_from_tests (back : @RuntimeBack ctx s services window environment
      R fed indices H historyFinite)
    (agrees : RuntimePairedStart window environment R fed indices record basis)
    {Mask : Type} [finite : Fintype Mask]
    (tests : @RuntimePaidTests w s ctx services window environment R fed indices H
      historyFinite record basis results witness secret offset Mask finite) :
    RuntimeExactAt window environment R indices record basis results witness secret offset :=
  let observed := @runtime_record_from_pair_tests w s ctx services window environment R fed
    indices H historyFinite record basis results witness secret offset
  (@observed back agrees Mask finite tests).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
