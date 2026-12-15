/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Calibrated
import QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Observation

/-! # The restarted retained records carry the exact weighted offset floor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Source Query.Sparse.Source.PreparedReset
open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma observed_offset_payoff {Label Value : Type} [Fintype Label] [Fintype Value]
    {R : Register} (state : ExecutionState Label R) (read : Label → Value) (payoff : Value → ℝ) :
    let indicator := fun value label =>
      if read label = value then Effect.one R else Effect.zero R
    (∑ value, state.effectWeight (indicator value) * payoff value) =
      ∑ label, (state.block label).mass * payoff (read label) := by
  dsimp only
  simp only [ExecutionState.effectWeight_observed_mass,
    ExecutionState.mapClassical_block_mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro label _
  simp [ite_mul]

private def RecordPayoffMass {Label Value : Type} [Fintype Label] {R : Register}
    (state : ExecutionState Label R) (read : Label → Value) (payoff : Value → ℝ) : ℝ :=
  ∑ label, (state.block label).mass * payoff (read label)

private def RecordPayoffFloor {Label Value : Type} [Fintype Label] {R : Register}
    (state : ExecutionState Label R) (read : Label → Value) (payoff : Value → ℝ)
    (total threshold : ℝ) : Prop :=
  total * threshold ≤ RecordPayoffMass state read payoff

private lemma record_payoff_from_events {Label Value : Type}
    [Fintype Label] [Fintype Value] {R : Register}
    (state : ExecutionState Label R) (read : Label → Value) (payoff measured : Value → ℝ)
    (total : ℝ) {threshold : ℝ}
    (calibrated : total * threshold ≤ ∑ value, measured value * payoff value)
    (same : ∀ value, measured value = state.effectWeight
      (fun entry => if read entry = value then Effect.one R else Effect.zero R)) :
    RecordPayoffFloor state read payoff total threshold := by
  have weighted :
      (∑ value, measured value * payoff value) = RecordPayoffMass state read payoff := by
    simp only [same]
    exact observed_offset_payoff state read payoff
  exact calibrated.trans_eq weighted

private lemma record_payoff_from_stored_events
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {R : Register}
    {H : Type} [Fintype H] {shape : CShape}
    (environment : (StoredWordInput.model services).Environment)
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (state : State ctx R (services.HiddenState × H))
    (read : CInputRef ctx shape) (payoff : shape.Value → ℝ)
    {threshold : ℝ} (floor : state.mass * threshold ≤
      ∑ value, circuitStoredEventMass code environment state
        (fun store => decide (store.read read = value)) * payoff value) :
    RecordPayoffFloor (code.execute environment R state)
      (fun record => record.1.read read) payoff state.mass threshold := by
  let observed (value : shape.Value) := circuitStoredEventMass code environment state
    (fun store => decide (store.read read = value))
  exact record_payoff_from_events (code.execute environment R state)
    (fun record => record.1.read read) payoff observed state.mass floor (by
      intro value
      simp only [observed, circuitStoredEventMass, decide_eq_true_eq])

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {R : Register} {H : Type} [Fintype H] {w scalarWidth : Nat}
  (environment : (StoredWordInput.model services).Environment)
  (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (w + w) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
  (witness : Input.Witness w scalarWidth)
  (state : State ctx R (services.HiddenState × H))

/-- Calibrate the conditional attempt on the full records returned by the actual restart. -/
private lemma restart_calibrated_record_mass
    (valid : ReadSupport state input (Input.valid witness))
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    let restart := restartSameBank bank physical same positions placement input raw scratch services
    let prepared := restart.execute environment R state
    let read := CInputRef.storage raw.toCStorageRef
    RecordPayoffFloor prepared (fun record => record.1.read read)
      (Factory.Prepared.calibratedPayoff witness) (ExecutionState.mass state) threshold :=
  let restart := restartSameBank bank physical same positions placement input raw scratch services
  let read : CInputRef ctx (PointEquality.RawPointShape w) := .storage raw.toCStorageRef
  let floor := restart_calibrated_effect_lower environment bank physical same positions
    placement input raw scratch witness state valid lower
  record_payoff_from_stored_events environment restart state read
    (Factory.Prepared.calibratedPayoff witness) floor

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
