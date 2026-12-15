/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Observation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.OffsetMean

/-! # The real restart's measured offset effects retain the full paid average -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Source Query.Sparse.Source.PreparedReset
open scoped BigOperators

private lemma finite_weighted_sum {Value A : Type} [Fintype Value] [NonUnitalSemiring A]
    (total : A) (weight observed payoff : Value → A)
    (events : ∀ value, observed value = total * weight value) :
    (∑ value, observed value * payoff value) =
      total * ∑ value, weight value * payoff value := by
  let weighted : Value → A := fun value => weight value * payoff value
  have terms : (fun value => observed value * payoff value) =
      (fun value => total * weighted value) := by
    funext value
    exact (congrArg (fun mass : A => mass * payoff value) (events value)).trans
      (mul_assoc total (weight value) (payoff value))
  exact (congrArg (fun terms : Value → A => Finset.univ.sum terms) terms).trans
    (Finset.mul_sum Finset.univ weighted total).symm

private lemma weighted_offset_effect {Index Value : Type} [Fintype Index] [Fintype Value]
    (law : PMF Index) (label : Index → Value) (total : ℝ) (observed payoff : Value → ℝ)
    (events : ∀ value, observed value = total * ((law.map label) value).toReal) :
    (∑ value, observed value * payoff value) =
      total * ∑ index, (law index).toReal * payoff (label index) := by
  let weight (value : Value) : ℝ := ((law.map label) value).toReal
  have scaled := finite_weighted_sum total weight observed payoff events
  exact scaled.trans (congrArg (fun mean : ℝ => total * mean)
    (Factory.Prepared.mapped_payoff law label payoff))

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

private abbrev RawOffset (w : Nat) := CShape.Value (PointEquality.RawPointShape w)

local instance : DecidableEq (RawOffset w) := Classical.decEq _

private def actualOffsetEffect (state : State ctx R (services.HiddenState × H))
    (value : RawOffset w) : ℝ :=
  let restart := restartSameBank bank physical same positions placement input raw scratch services
  circuitStoredEventMass restart environment state
    (fun store => decide (store.read (.storage raw.toCStorageRef) = value))

private def paidOffset (index : Fin (witness.instanceData.subgroupOrder - 1)) : RawOffset w :=
  OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val)

private lemma actual_offset_effect_eq (state : State ctx R (services.HiddenState × H))
    (valid : ReadSupport state input (Input.valid witness)) (value : RawOffset w) :
    actualOffsetEffect environment bank physical same positions placement input raw scratch
      state value =
      state.mass *
        (((Factory.Prepared.paidLaw witness).map (paidOffset witness)) value).toReal := by
  let test := fun selected : RawOffset w => decide (selected = value)
  have actual := restartSameBank_offset_event environment bank physical same positions placement
    input raw scratch witness state valid test
  have law := Factory.Prepared.mapped_indicator_mass
    (Factory.Prepared.paidLaw witness) (paidOffset witness) value
  exact actual.trans (congrArg (fun mass : ENNReal => state.mass * mass.toReal) law)

private def RestartCalibratedFloor (witness : Input.Witness w scalarWidth)
    (total : ℝ) (observed : RawOffset w → ℝ) (threshold : ℝ) : Prop :=
  total * threshold ≤ ∑ value, observed value * Factory.Prepared.calibratedPayoff witness value

private lemma calibrated_floor_from_observations
    (witness : Input.Witness w scalarWidth) (total : ℝ) (nonnegative : 0 ≤ total)
    (observed : RawOffset w → ℝ)
    (events : ∀ value,
      observed value = total * (((Factory.Prepared.paidLaw witness).map
        (paidOffset witness)) value).toReal)
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    RestartCalibratedFloor witness total observed threshold := by
  have actual := weighted_offset_effect (Factory.Prepared.paidLaw witness) (paidOffset witness)
    total observed (Factory.Prepared.calibratedPayoff witness) events
  exact (mul_le_mul_of_nonneg_left lower nonnegative).trans_eq actual.symm

/-- The exact paid fresh draw yields the same calibrated fraction of any pending mass. -/
private lemma restart_calibrated_effect_lower
    (state : State ctx R (services.HiddenState × H))
    (valid : ReadSupport state input (Input.valid witness))
    {threshold : ℝ} (lower : threshold ≤ Factory.Prepared.calibratedPaidMean witness) :
    RestartCalibratedFloor witness state.mass (actualOffsetEffect environment bank physical same
      positions placement input raw scratch state) threshold :=
  calibrated_floor_from_observations witness state.mass state.mass_nonneg
    (actualOffsetEffect environment bank physical same positions placement input raw scratch state)
    (actual_offset_effect_eq environment bank physical same positions placement input raw scratch
      witness state valid) lower

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
