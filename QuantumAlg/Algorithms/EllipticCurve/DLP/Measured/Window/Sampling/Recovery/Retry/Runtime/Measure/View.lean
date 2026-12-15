/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Single
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Observation

/-! # One actual recorded observation, evaluated at the affine generator power -/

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
  {window : WindowIndex (Nat.add s 4) → Circuit (Call.Control.model services) ctx ctx true}
  {R : Register} {fed : WindowStepState window (PairedExecutionReference s R)}
  (data : PairedScheduleData window R fed)
  (environment : (Call.Control.model services).Environment)

private def runtime_open_view (witness : Input.Witness w s)
    (offset : CShape.Value (PointEquality.RawPointShape w)) :=
  @PairedObservation.mk (Nat.add s 4) ctx BitWord.model services window R fed data
    environment (runtimeAdmissible witness offset) (schedule (Nat.add s 4))

variable {H : Type} [historyFinite : Fintype H]
  (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)
  (results : BitPosition (Nat.add s 4) → CWriteRef ctx (.finite 2))

private def runtime_record_view (witness : Input.Witness w s)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (offset : CShape.Value (PointEquality.RawPointShape w)) :=
  let view := @runtime_open_view ctx w s services window R fed data environment witness offset
  @view H historyFinite record basis (runtimePairOutput witness offset)
    (runtimePairEvaluate witness offset) (runtimeRecover witness secret)
    (storedRoundFrequencies results)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
