/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Support.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Chronology
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Measure.Pair

/-! # Pull back the full paired retry and prepare its two uniform sources -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Circuit.execute

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register)

private def retrySourceHeads :
    SelectedSourceHeads R environment
      (retryPairedWindowCode base w s empty params within odd nontrivial services) where
  atIndex index := retry_affine_source_head base w s empty params within odd nontrivial
    (positionForWindowIndex index) services environment R
  syntax_eq := retry_window_source_code_at base w s empty params within odd nontrivial
    services environment R
  before_eq index := chronological_cut_before w (positionForWindowIndex index) R
  after_eq index := chronological_cut_after w (positionForWindowIndex index) R
  agrees index _ _ state clear := by
    let position := positionForWindowIndex index
    let bank := retry_affine_bank base w s empty params within odd nontrivial position
    let ports := retry_affine_ports base w s empty params within odd nontrivial position
    let scratch := retryResetResult base w s empty
    let coordinates := chronologicalCutCoordinates w position
    have wires : ∀ bit, ports.wires bit = commonWindowWire bank bit := fun _ => rfl
    have future := paired_source_future_zero w position R state clear
    exact raw_fed_source_head_agrees bank ports scratch coordinates services environment R
      wires state future

private lemma retry_source_pullback (H : Type) [Fintype H] :
    let code := retryPairedWindowCode base w s empty params within odd nontrivial services
    let fed := retryFedWindow base w s empty params within odd nontrivial services environment R
    PullsBack (fedWindowSequence code environment (PairedExecutionReference s R)
      fed (schedule (Nat.add s 4)) H) := by
  intro code fed
  refine fed_window_sequence_pullback code environment (PairedExecutionReference s R)
    fed ?_ (schedule (Nat.add s 4)) H
  intro index History _
  let position := positionForWindowIndex index
  let bank := retry_affine_bank base w s empty params within odd nontrivial position
  let ports := retry_affine_ports base w s empty params within odd nontrivial position
  let scratch := retryResetResult base w s empty
  let coordinates := chronologicalCutCoordinates w position
  have back := raw_fed_window_pullback (S := PairedWindowSource (Nat.add s 4))
    (before := windowSourceStart position) (later := windowSourceLater position)
    bank ports scratch coordinates services environment R (History := History)
  let same := retry_window_source_code_at base w s empty params within odd nontrivial
    services environment R index
  let literal := (actualWindowResetCode ports scratch services).seq
    ((bank.commonCode services).seq (sparseInverseCode ports services))
  let transform := @path_cast_pullback (Call.Control.model services) (RetryContext base w s empty)
    literal (code index) same (PairedExecutionReference s R) History _
  exact transform (sparseRawFedMeasured (S := PairedWindowSource (Nat.add s 4)) bank ports
    scratch coordinates services environment R (History := History)) back

private lemma retry_source_start {H : Type} [finite : Fintype H]
    (record : Store (RetryContext base w s empty) × (Prod services.HiddenState H))
    (basis : (RetryContext base w s empty).register.Index) :
    let code := retryPairedWindowCode base w s empty params within odd nontrivial services
    let fed := retryFedWindow base w s empty params within odd nontrivial services environment R
    @RuntimePairedStart (RetryContext base w s empty) s services code environment R fed
      (schedule (Nat.add s 4)) H finite record basis := by
  intro code fed reference
  let heads := retrySourceHeads base w s empty params within odd nontrivial services environment R
  let start := pairedZeroRecord (scalarWidth := s) record basis reference
  have legal := source_initial_zero_of_pure (scalarWidth := s) record basis reference
  have same := selected_source_chronology heads
    (fun index => same_context_reference_supported (code index) environment) H start legal
  have ready := paired_initial_record_prepared (scalarWidth := s) record basis reference
  let indices := schedule (Nat.add s 4)
  have prepared : selected_source_preparation (services := services) R indices H start =
      windowBasisRecord record basis (fullRangePairedState (Nat.add s 4)) reference := ready
  change FedSequenceAgrees code environment (PairedExecutionReference s R) fed indices H
    (selected_source_preparation (services := services) R indices H start) start at same
  rw [prepared] at same
  exact same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
