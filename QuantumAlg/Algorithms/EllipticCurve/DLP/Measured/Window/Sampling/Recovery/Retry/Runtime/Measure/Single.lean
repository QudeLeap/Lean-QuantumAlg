/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Pair
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.AtRecord
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Reserve

/-! # Recover the original paid observation on one actual loaded record -/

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

variable {w s : Nat}

private def runtimePairOutput (witness : Input.Witness w s)
    (offset : CShape.Value (PointEquality.RawPointShape w)) :=
  pair_output_register (Nat.add s 4) (ECDLP.Canonical.problem witness.instanceData)
    (Window.Source.rawOffsetAffineData witness offset).1

private def runtimePairEvaluate (witness : Input.Witness w s)
    (offset : CShape.Value (PointEquality.RawPointShape w)) :=
  group_labels_at_generator_power (Nat.add s 4) (ECDLP.Canonical.problem witness.instanceData)
    (Window.Source.rawOffsetAffineData witness offset).1

private def runtimeRecover (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData)) :=
  recoverableEvent (order := (ECDLP.Canonical.problem witness.instanceData).order)
    (Nat.add s 4) secret.secret

private def runtimeAdmissible (witness : Input.Witness w s)
    (offset : CShape.Value (PointEquality.RawPointShape w)) :=
  fun branch => branch ∈ actualAdmissibleBranches witness offset

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (window : WindowIndex (Nat.add s 4) → Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment) (R : Register)
  (fed : WindowStepState window (PairedExecutionReference s R))
  (indices : List (WindowIndex (Nat.add s 4))) {H : Type} [historyFinite : Fintype H]
  (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)

private def runtime_local_pair_test :=
  @RuntimePairTests ctx s services window environment R fed indices H historyFinite record basis

private def runtime_observation_at_pair :=
  @runtime_paid_of_pair_tests ctx s services window environment R fed indices H historyFinite
    record basis

variable (results : BitPosition (Nat.add s 4) → CWriteRef ctx (.finite 2))
  (witness : Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (offset : CShape.Value (PointEquality.RawPointShape w))

private def RuntimePaidTests {Mask : Type} [finite : Fintype Mask] : Type :=
  let test := @runtime_local_pair_test s ctx services window environment R fed indices
    H historyFinite record basis
  @test (runtimePairOutput witness offset) (runtimePairEvaluate witness offset)
    (runtimeRecover witness secret) (runtimeAdmissible witness offset)
    (storedRoundFrequencies results) Mask finite

private def runtime_record_from_pair_tests :=
  let test := @runtime_observation_at_pair s ctx services window environment R fed indices
    H historyFinite record basis
  @test (runtimePairOutput witness offset) (runtimePairEvaluate witness offset)
    (runtimeRecover witness secret) (runtimeAdmissible witness offset)
    (storedRoundFrequencies results)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
