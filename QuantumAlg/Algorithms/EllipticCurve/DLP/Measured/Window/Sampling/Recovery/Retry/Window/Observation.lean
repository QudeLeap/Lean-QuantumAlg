/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Sources
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Applying
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Amplitude

/-! # Measured retry weight from one accepted set of columns and its physical outcome masks -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Window.Source ClassicalRoutines.EllipticCurve
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

attribute [local irreducible] Sampling.schedule Sampling.windowCount windowSequenceDomain
  actualAdmissibleBranches

private def runtime_weight_with_support {P A B : Prop} {Q : Type}
    (deriveWeight : PLift (P → Q → A)) (supported : PLift (B → P)) (readout : Q) :
    PLift (B → A) := PLift.up (fun columns => deriveWeight.down (supported.down columns) readout)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (witness : Input.Witness w s)
  (offset : CShape.Value (PointEquality.RawPointShape w))

private def retry_arithmetic_tags :=
  let slots := RetryArithmeticMask base w s empty params within odd nontrivial services
  let widths := pairedActualReadoutWidth w s
  let indices := schedule (Nat.add s 4)
  fun raw => (chronologicalMaskTags slots widths indices raw).2

private def retry_mask_amplitude :=
  let slots := RetryArithmeticMask base w s empty params within odd nontrivial services
  let indices := schedule (Nat.add s 4)
  @arithmeticMaskAmplitude _ slots (fun _ _ => Inputs.originalPointWordAmplitude w) indices

@[instance_reducible]
private def retry_arithmetic_finite :=
  let finite := retry_arithmetic_mask_finite base w s empty params within odd nontrivial services
  chronologicalMaskFintype finite (schedule (Nat.add s 4))

variable {H : Type} [finite : Fintype H]
  (record : Prod (Store (RetryContext base w s empty)) (Prod services.HiddenState H))
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))

private def retry_observed_frequency :=
  let observed := @retry_recorded_frequency_at_initial base w s empty params within odd
    nontrivial services environment witness.curve.field R H finite
  fun state ready => observed state ready record

private def retry_observation_view :=
  let basis := retry_raw_point_basis base w s empty record.1
  let code := retryPairedWindowCode base w s empty params within odd nontrivial services
  let step := retryFedWindow base w s empty params within odd nontrivial services environment R
  let data := sparseRetrySchedule base w s empty params within odd nontrivial services
    environment R witness offset
  let read := retryResult base w s empty
  let arithmetic := RetryArithmeticMask base w s empty params within odd nontrivial services
  let mask := ChronologicalMasks arithmetic (schedule (Nat.add s 4))
  let finiteMask := retry_arithmetic_finite base w s empty params within odd nontrivial services
  let keep := retry_arithmetic_tags base w s empty params within odd nontrivial services
  let amplitude := retry_mask_amplitude base w s empty params within odd nontrivial services
  @runtime_record_view (RetryContext base w s empty) w s services code R step data
    environment H finite record basis read witness secret offset mask finiteMask keep amplitude

private def retry_observed_terminal (legal : rawOffsetDomain witness offset) :=
  let code := retryPairedWindowCode base w s empty params within odd nontrivial services
  let step := retryFedWindow base w s empty params within odd nontrivial services environment R
  let data := sparseRetrySchedule base w s empty params within odd nontrivial services
    environment R witness offset
  let view := @retry_observation_view base w s empty params within odd nontrivial services
    environment R witness offset H finite record secret
  let terminal := sparse_retry_terminal base w s empty params within odd nontrivial services
    environment R witness offset
  let fiber := sparse_retry_fiber base w s empty params within odd nontrivial services
    environment R witness offset legal
  @PairedObservation.Readout.mk (Nat.add s 4) (RetryContext base w s empty) BitWord.model
    services code R step data view terminal fiber

private def retry_observed_readout (legal : rawOffsetDomain witness offset) :=
  let pack := @retry_observed_terminal base w s empty params within odd nontrivial services
    environment R witness offset H finite record secret legal
  let observed := @retry_observed_frequency base w s empty params within odd nontrivial services
    environment R witness H finite record
  let weight := arithmetic_mask_amplitude_of_tags
    (RetryArithmeticMask base w s empty params within odd nontrivial services)
    (pairedActualReadoutWidth w s) (fun _ _ => Inputs.originalPointWordAmplitude w)
    (schedule (Nat.add s 4))
  let normalized := retry_arithmetic_mask_mass base w s empty params within odd nontrivial
    services (schedule (Nat.add s 4))
  pack observed weight normalized

private def retry_measured_exact :=
  let basis := retry_raw_point_basis base w s empty record.1
  let code := retryPairedWindowCode base w s empty params within odd nontrivial services
  let step := retryFedWindow base w s empty params within odd nontrivial services environment R
  let data := sparseRetrySchedule base w s empty params within odd nontrivial services
    environment R witness offset
  let read := retryResult base w s empty
  let arithmetic := RetryArithmeticMask base w s empty params within odd nontrivial services
  let mask := ChronologicalMasks arithmetic (schedule (Nat.add s 4))
  let finiteMask := retry_arithmetic_finite base w s empty params within odd nontrivial services
  let keep := retry_arithmetic_tags base w s empty params within odd nontrivial services
  let amplitude := retry_mask_amplitude base w s empty params within odd nontrivial services
  let assess := @runtime_weight_from_view (RetryContext base w s empty) w s services code R
    step data environment H finite record basis read witness secret offset mask finiteMask keep
      amplitude
  let back := retry_source_pullback base w s empty params within odd nontrivial services
    environment R H
  let start := @retry_source_start base w s empty params within odd nontrivial services
    environment R H finite record basis
  PLift.up (assess.down back start)

private def retry_pack_support :=
  let basis := retry_raw_point_basis base w s empty record.1
  let code := retryPairedWindowCode base w s empty params within odd nontrivial services
  let step := retryFedWindow base w s empty params within odd nontrivial services environment R
  let data := sparseRetrySchedule base w s empty params within odd nontrivial services
    environment R witness offset
  let read := retryResult base w s empty
  let arithmetic := RetryArithmeticMask base w s empty params within odd nontrivial services
  let mask := ChronologicalMasks arithmetic (schedule (Nat.add s 4))
  let finiteMask := retry_arithmetic_finite base w s empty params within odd nontrivial services
  let keep := retry_arithmetic_tags base w s empty params within odd nontrivial services
  let amplitude := retry_mask_amplitude base w s empty params within odd nontrivial services
  @runtime_supported_at_record (RetryContext base w s empty) w s services code R
    step data environment H finite record basis read witness secret offset mask finiteMask
    keep amplitude

private def retry_measured_support
    (legal : rawOffsetDomain witness
      (record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef)))
    (ready : ActualRetryRowsReady base w s empty params within odd nontrivial witness record.1) :=
  let raw := record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef)
  let pack := @retry_pack_support base w s empty params within odd nontrivial services
    environment R witness raw H finite record secret
  let admitted := sparse_retry_reset_ready base w s empty params within odd nontrivial services
    environment R witness raw
  let first := @sparse_retry_initial base w s empty params within odd nontrivial services
    environment R witness H record legal
  let present := And.intro (initial_scheduled_suffix (Nat.add s 4)) (And.intro (Eq.refl raw) ready)
  pack admitted first present

private def retry_measured_weight
    (legal : rawOffsetDomain witness
      (record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef)))
    (ready : ActualRetryRowsReady base w s empty params within odd nontrivial witness record.1) :=
  let raw := record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef)
  let assess := @retry_measured_exact base w s empty params within odd nontrivial services
    environment R witness raw H finite record secret
  let readout := @retry_observed_readout base w s empty params within odd nontrivial services
    environment R witness raw H finite record secret legal
  let supported := @retry_measured_support base w s empty params within odd nontrivial services
    environment R witness H finite record secret legal ready
  runtime_weight_with_support assess supported readout

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
