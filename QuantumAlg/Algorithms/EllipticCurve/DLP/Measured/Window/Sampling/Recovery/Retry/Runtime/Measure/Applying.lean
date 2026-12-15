/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.View
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Exact
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Tests

/-! # The measured paired observation certifies its own pure-state weight -/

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
  {H : Type} [historyFinite : Fintype H]
  (record : Prod (Store ctx) (Prod services.HiddenState H)) (basis : ctx.register.Index)
  (results : BitPosition (Nat.add s 4) → CWriteRef ctx (.finite 2))
  (witness : Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (offset : CShape.Value (PointEquality.RawPointShape w))
  (Mask : Type) (finite : Fintype Mask)
  (masked : ChronologicalMasks data.outcome (schedule (Nat.add s 4)) → Mask)
  (amplitude : Mask → ℂ)

private def runtime_tests_from_readout :=
  let view := @runtime_record_view ctx w s services window R fed data environment H
    historyFinite record basis results witness secret offset Mask finite masked amplitude
  @PairedObservation.paidTests (Nat.add s 4) ctx BitWord.model services window R fed data view

private def runtime_weight_from_view :=
  let observe := @runtime_exact_from_tests ctx w s services window environment R fed
    (schedule (Nat.add s 4)) H historyFinite record basis results witness secret offset
  let tests := @runtime_tests_from_readout ctx w s services window R fed data environment H
    historyFinite record basis results witness secret offset Mask finite masked amplitude
  PLift.up (fun back agrees facts readout =>
    @observe back agrees Mask finite (tests facts readout))

private def runtime_supported_at_record
    (admitted : PairedScheduleData.admits data (runtimeAdmissible witness offset))
    (initial : PairedScheduleData.initial data (runtimeAdmissible witness offset)
      (schedule (Nat.add s 4))
      record basis) :=
  let view := @runtime_record_view ctx w s services window R fed data environment H
    historyFinite record basis results witness secret offset Mask finite masked amplitude
  let pack := @PairedObservation.Supported.mk (Nat.add s 4) ctx BitWord.model services
    window R fed data view
  fun present => PLift.up (fun columns => pack columns admitted initial present)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
