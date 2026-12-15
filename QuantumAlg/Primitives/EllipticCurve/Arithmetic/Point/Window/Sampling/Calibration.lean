/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Util.EllipticCurve.DLP
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Average.Calibration
import all QuantumAlg.Util.EllipticCurve.FullRange.SampledOffset
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source

/-! # Calibration of the actual chronology and the same paid offset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open FullRange FiniteAverage ECDLP.Measured ClassicalAlgorithms.Modular

/-- The complete original paired schedule has at most twice the physical branch width. -/
lemma schedule_length_le_twice_width (width : Nat) : (schedule width).length ≤ 2 * width := by
  rw [schedule_length]
  unfold windowCount Nat.FixedWidth.Window.Chronology.windowCount
  split_ifs <;> omega

/-- The actual large-order flag supplies the same error and order margins in both backends. -/
lemma original_mean_exceptionalMass_le_cutoff {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let problem := ECDLP.Canonical.problem witness.instanceData
    let width := scalarWidth + 4
    let steps := windowCount width + windowCount width
    mean (candidateOffsets problem)
        (exceptionalMass width steps (Source.originalWindowSelected width)
          (fun branch step => Source.originalWindowAddend witness branch step)) ≤ 1 / 1024 := by
  intro problem width steps
  have length : steps ≤ 2 * width := by
    simpa only [schedule_length] using schedule_length_le_twice_width width
  exact candidateOffsets_mean_exceptionalMass_le_cutoff problem width steps
    (Source.originalWindowSelected width) (fun branch step =>
      Source.originalWindowAddend witness branch step) length (Nat.lt_of_not_ge large)

/-- The lower bound charged to this offset by the complete original window sequence. -/
def recoverablePayoff {capacity scalarWidth : Nat} (witness : Input.Witness capacity scalarWidth)
    (seed : witness.curve.curve.GroupPoint) : ℝ :=
  let width := scalarWidth + 4
  let steps := windowCount width + windowCount width
  max 0 ((55 : ℝ) / 64 - 1 / witness.instanceData.subgroupOrder -
    4 * Real.sqrt (exceptionalMass width steps (Source.originalWindowSelected width)
      (fun branch step => Source.originalWindowAddend witness branch step) seed))

/-- The complete uniform offset set gives the calibrated 39/64 lower bound. -/
lemma mean_recoverablePayoff_ge {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    (39 : ℝ) / 64 ≤ mean (candidateOffsets (ECDLP.Canonical.problem witness.instanceData))
      (recoverablePayoff witness) := by
  let problem := ECDLP.Canonical.problem witness.instanceData
  let width := scalarWidth + 4
  let steps := windowCount width + windowCount width
  have length : steps ≤ 2 * width := by
    simpa only [schedule_length] using schedule_length_le_twice_width width
  have largeOrder : 1 + 4096 * width < problem.order := Nat.lt_of_not_ge large
  have orderAtLeastEight : 8 ≤ problem.order := by
    have atLeast := SuccessParameters.cutoff_lower scalarWidth
    change 16385 ≤ 1 + 4096 * width at atLeast
    omega
  exact candidateOffsets_mean_floor_ge problem width steps
    (Source.originalWindowSelected width) (fun branch step =>
      Source.originalWindowAddend witness branch step) length largeOrder
    orderAtLeastEight (recoverablePayoff witness) (fun _ _ => le_max_right _ _)

private def affineBlank {capacity : Nat} (curve : CurveSpec capacity)
    (point : AffinePoint curve.curve) : Window.Raw capacity :=
  (Point.Inversion.Normal.Readout.blank capacity (coordinateWord curve point.x)
    (coordinateWord curve point.y) (false, (false, false)), (0, 0))

private lemma affinePoint_eq_of_coordinates {capacity : Nat} (curve : CurveSpec capacity)
    (first second : AffinePoint curve.curve) (x : first.x = second.x) (y : first.y = second.y) :
    first = second := by
  cases first
  cases second
  cases x
  cases y
  rfl

private lemma affineBlank_injective {capacity : Nat} (curve : CurveSpec capacity) :
    Function.Injective (affineBlank curve) := by
  intro first second same
  have x := congrArg (fun state : Window.Raw capacity => Point.Frame.work2 state.1) same
  change Point.Frame.work2
      (Point.Inversion.Normal.Readout.blank capacity (coordinateWord curve first.x)
        (coordinateWord curve first.y) (false, (false, false))) =
    Point.Frame.work2
      (Point.Inversion.Normal.Readout.blank capacity (coordinateWord curve second.x)
        (coordinateWord curve second.y) (false, (false, false))) at x
  rw [Point.Inversion.Normal.Readout.blank_work2,
    Point.Inversion.Normal.Readout.blank_work2] at x
  have y := congrArg (fun state : Window.Raw capacity => Point.Frame.numerator state.1) same
  change coordinateWord curve first.y = coordinateWord curve second.y at y
  let : NeZero curve.field.modulus := ⟨Nat.ne_of_gt (modulusSpec_modulus_pos curve.field)⟩
  apply affinePoint_eq_of_coordinates curve
  · exact ZMod.val_injective _ (congrArg Fin.val x)
  · exact ZMod.val_injective _ (congrArg Fin.val y)

/-- The original sampled offset has the exact affine representative used by W1. -/
lemma sampledOffset_matches_source {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (index : Fin (witness.instanceData.subgroupOrder - 1)) :
    let raw := OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val)
    witness.instanceData.basePoint.toGroupPoint ^ (Source.rawOffsetAffineData witness raw).1 =
      sampledOffset (ECDLP.Canonical.problem witness.instanceData) index := by
  intro raw
  have lower : 1 ≤ 1 + index.val := by omega
  have upper : 1 + index.val < witness.instanceData.subgroupOrder := by
    have bounded := index.isLt
    omega
  have fits := witness.order_le_capacity
  have domain : Source.rawOffsetDomain witness raw :=
    ⟨1 + index.val, lower, upper, upper.trans_le fits, rfl⟩
  let chosen := Source.rawOffsetAffineData witness raw
  have stored := Source.rawOffsetAffineData_spec witness raw domain
  obtain ⟨actual, represented, blank⟩ :=
    Source.original_raw_offset_affine witness (1 + index.val) lower upper
  have sameBlank : affineBlank witness.curve chosen.2 = affineBlank witness.curve actual :=
    stored.2.2.2.symm.trans blank
  have samePoint := congrArg AffinePoint.toMathlib (affineBlank_injective witness.curve sameBlank)
  apply (groupPointEquiv witness.curve.curve).mulEquiv.injective
  change (witness.instanceData.basePoint.toGroupPoint ^ chosen.1).toMathlib =
    (witness.instanceData.basePoint.toGroupPoint ^ (1 + index.val)).toMathlib
  rw [Source.groupPoint_pow_toMathlib, Source.groupPoint_pow_toMathlib]
  exact stored.2.2.1.symm.trans (samePoint.trans represented)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
