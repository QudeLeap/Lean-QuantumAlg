/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.Refs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.LabelSupport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Suffix.PhaseCoordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Observation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.GoodFiber
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.AtPower

/-! # Paired schedule for a freshly loaded sparse retry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open Sampling (schedule)
open Sampling.Recovery (ActualRetryRowsReady)
open Window.Source (originalFirstIndex rawOffsetAffineData rawOffsetDomain)
open ClassicalRoutines.EllipticCurve.PointEquality (RawPointShape)

noncomputable section

attribute [local irreducible] Sampling.schedule actualAdmissibleBranches
attribute [local irreducible] retryWindowData retryRawWrite

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
  (offset : CShape.Value (RawPointShape w))

private def sparseRetrySchedule :
    PairedScheduleData (retryPairedWindowCode base w s empty params within odd nontrivial services)
      R (retryFedWindow base w s empty params within odd nontrivial services environment R) where
  domain := retryWindowInputDomain base w s empty params within odd nontrivial services R
  outcome := RetryMeasuredMask base w s empty params within odd nontrivial services
  finite := retryMeasuredMaskFinite base w s empty params within odd nontrivial services
  one := certified_retry_measured_step base w s empty params within odd nontrivial
    services environment R witness.curve.field
  label row rest := pointBranchLabel (ctx := RetryContext base w s empty)
    (retryPhysicalWires base w s empty) witness offset R (consumedWindows rest) row.1 row.2
  phase row rest store := chronologicalPhaseAtCut (retryResult base w s empty)
    (consumedWindows rest) store row.1
  legal rest store := ScheduledSuffix rest ∧
    store.read (.storage (retryRawWrite base w s empty).toCStorageRef) = offset ∧
    ActualRetryRowsReady base w s empty params within odd nontrivial witness store
  arithmetic _ _ := Inputs.originalPointWordAmplitude w

private lemma sparse_retry_reset_ready :
    (sparseRetrySchedule base w s empty params within odd nontrivial services environment R
      witness offset).admits (fun row => row ∈ actualAdmissibleBranches witness offset) := by
  intro left right _ _ index rest H _ state supported
  let position := positionForWindowIndex index
  let bank := retry_affine_bank base w s empty params within odd nontrivial position
  let ports := retry_affine_ports base w s empty params within odd nontrivial position
  have wires (bit : Fin _) : ports.wires bit = commonWindowWire bank bit := rfl
  let clear := paired_chronological_window_clear bank ports wires witness offset R
    (consumedWindows (index :: rest)) left.1 right.1 left.2 right.2 state
  exact clear supported.1

private lemma sparse_retry_terminal :
    (sparseRetrySchedule base w s empty params within odd nontrivial services environment R
      witness offset).terminal (fun row => row ∈ actualAdmissibleBranches witness offset)
        (storedRoundFrequencies (retryResult base w s empty)) := by
  intro row _ store
  let ports := retryWindowPorts base w s empty params within odd nontrivial (originalFirstIndex s)
  exact (scheduled_terminal_phase ports store row.1).down

private lemma sparse_retry_fiber (legal : rawOffsetDomain witness offset) :
    (sparseRetrySchedule base w s empty params within odd nontrivial services environment R
      witness offset).fiber (fun row => row ∈ actualAdmissibleBranches witness offset)
        (group_labels_at_generator_power (Nat.add s 4)
          (ECDLP.Canonical.problem witness.instanceData)
          (rawOffsetAffineData witness offset).1) := by
  intro left right first last
  let wires := retryPhysicalWires base w s empty
  exact (@terminal_good_branch_fiber w s (RetryContext base w s empty) wires witness offset
    R left.1 right.1 legal first last left.2 right.2).down

private lemma sparse_retry_initial {H : Type}
    (record : Store (RetryContext base w s empty) × (services.HiddenState × H))
    (legal : rawOffsetDomain witness
      (record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef))) :
    let raw := record.1.read (.storage (retryRawWrite base w s empty).toCStorageRef)
    let basis := retry_raw_point_basis base w s empty record.1
    (sparseRetrySchedule base w s empty params within odd nontrivial services environment R
      witness raw).initial (fun row => row ∈ actualAdmissibleBranches witness raw)
        (schedule (Nat.add s 4)) record basis := by
  intro raw basis
  dsimp only [PairedScheduleData.initial, sparseRetrySchedule, pairedPlace]
  rintro ⟨branch, external⟩ good
  let label := @retry_loaded_initial_label base w s empty witness R record.1 branch external
    legal (actual_good_branch_event witness raw branch good)
  let ports := retryWindowPorts base w s empty params within odd nontrivial (originalFirstIndex s)
  constructor
  · exact label.down
  · exact (scheduled_initial_phase ports record.1 branch).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
