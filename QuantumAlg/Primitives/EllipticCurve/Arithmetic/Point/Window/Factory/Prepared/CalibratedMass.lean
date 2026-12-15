/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Calibration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.OffsetMean

/-! # The calibrated Born lower bound under the actual paid offset law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve FullRange
open scoped BigOperators

attribute [local instance] Classical.decEq

/-- The same affine representative used by the chronology determines its pointwise bound. -/
def calibratedPayoff {w scalarWidth : Nat} (witness : Input.Witness w scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape w)) : ℝ :=
  let seed := witness.instanceData.basePoint.toGroupPoint ^
    (Source.rawOffsetAffineData witness value).1
  Sampling.recoverablePayoff witness seed

private def paidLaw {w scalarWidth : Nat} (witness : Input.Witness w scalarWidth) :
    PMF (Fin (witness.instanceData.subgroupOrder - 1)) :=
  ModuloSamplerProbe.moduloPMF (2 ^ scalarWidth) (witness.instanceData.subgroupOrder - 1)
    (Nat.sub_pos_of_lt witness.instanceData.subgroupOrder_prime.one_lt)
    ((Nat.sub_le _ _).trans witness.order_le_capacity)

/-- Expected payoff of the stored affine point computed from the actual random word. -/
def calibratedPaidMean {w s : Nat} (witness : Input.Witness w s) : ℝ :=
  ∑ index, (paidLaw witness index).toReal * calibratedPayoff witness
    (OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val))

private lemma calibratedPaidMean_eq {w s : Nat} (witness : Input.Witness w s) :
    calibratedPaidMean witness =
      ∑ index, (paidLaw witness index).toReal * Sampling.recoverablePayoff witness
        (sampledOffset (ECDLP.Canonical.problem witness.instanceData) index) := by
  apply Finset.sum_congr rfl
  intro index _
  unfold calibratedPayoff
  rw [Sampling.sampledOffset_matches_source witness index]

private lemma calibratedPayoff_paid_quarter {w s : Nat} (witness : Input.Witness w s)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s) :
    (1 / 4 : ℝ) ≤ calibratedPaidMean witness := by
  rw [calibratedPaidMean_eq]
  exact sampledOffset_success_quarter (ECDLP.Canonical.problem witness.instanceData) s
    (Nat.sub_pos_of_lt witness.instanceData.subgroupOrder_prime.one_lt)
    ((Nat.sub_le _ _).trans witness.order_le_capacity)
    (Sampling.recoverablePayoff witness) (fun _ _ => le_max_left _ _)
    (Sampling.mean_recoverablePayoff_ge witness large)

/-- Both exponent streams use the actual number of full and partial windows. -/
abbrev WindowOffsetBounds (order s : Nat) :=
  OffsetBounds order s (Sampling.windowCount (s + 4) + Sampling.windowCount (s + 4))

lemma calibratedPayoff_paid_four_fifths {w s : Nat} (witness : Input.Witness w s)
    (bounds : WindowOffsetBounds witness.instanceData.subgroupOrder s) :
    (4 / 5 : ℝ) ≤ calibratedPaidMean witness := by
  rw [calibratedPaidMean_eq]
  let width := s + 4
  let steps := Sampling.windowCount width + Sampling.windowCount width
  exact sampledOffset_success_four_fifths (ECDLP.Canonical.problem witness.instanceData)
    s width steps (Nat.sub_pos_of_lt witness.instanceData.subgroupOrder_prime.one_lt)
    ((Nat.sub_le _ _).trans witness.order_le_capacity) bounds
    (Source.originalWindowSelected width) (fun branch step =>
      Source.originalWindowAddend witness branch step)
    (Sampling.recoverablePayoff witness) (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)

/-- Lift either numerical bound through the same actual preparation on every reference. -/
lemma canonical_code_large_calibratedPayoff {w s : Nat} {services : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History] (witness : Input.Witness w s)
    (environment : (StoredWordInput.model services).Environment)
    (state : State (Input.Context.pre .quantum w s) Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum w s)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s)
    {floor : ℝ} (bound : floor ≤ calibratedPaidMean witness) :
    let base := Input.Context.pre .quantum w s
    let count := SmallOrder.Preparation.windowBaseCount s
    let empty := Input.Context.quantumWires .quantum w s
    let actual := code base w s count empty services (Input.Context.reference .quantum w s)
    let returned := actual.execute environment Reference state
    let offset := offsetRead base w s count empty
    state.mass * floor ≤
      ∑ record, (returned.block record).mass * calibratedPayoff witness (record.1.read offset) := by
  intro base count empty actual returned offset
  have law := canonical_code_large_offset_weighted_mass w s services witness
    environment Reference state validInput large (calibratedPayoff witness)
  exact (mul_le_mul_of_nonneg_left bound state.mass_nonneg).trans_eq law.symm

end

end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
