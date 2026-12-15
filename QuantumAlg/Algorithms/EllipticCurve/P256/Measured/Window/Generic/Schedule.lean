/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Point.Window.Enable.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Selector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Parameters

/-! # The original P-256 schedule and realized binary address split -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

private abbrev commonIndex :=
  Arithmetic.Point.Window.Sampling.chronologicalIndex 260

/-- The generated suffixes have the original P-256 signs, placement and execution order. -/
lemma commonField_parameters :
    let params := SparseInstance.parameters
    params.width = 256 ∧
      Arithmetic.Sparse.terms params = [(true, 224), (false, 192), (false, 96)] ∧
      Arithmetic.Sparse.modulus params = modulus :=
  ⟨rfl, SparseInstance.terms_eq, SparseInstance.modulus_eq⟩

/-- The borrowed common field and subgroup words occupy the complete 2052 input bits. -/
lemma commonInput_width : (ClassicalRoutines.EllipticCurve.Input.shape 256 256).bitWidth = 2052 :=
  ClassicalRoutines.EllipticCurve.Input.shape_bitWidth 256 256

private lemma commonIndex_eq (position : Fin 34) :
    commonIndex position =
      ⟨(chronologicalIndex position).stream, (chronologicalIndex position).logical⟩ := by
  refine Fin.addCases (m := 17) (n := 17) (fun i => ?_) (fun i => ?_) position
  · rw [chronologicalIndex_first]
    exact Arithmetic.Point.Window.Sampling.chronologicalIndex_first 260 i
  · rw [chronologicalIndex_second]
    exact Arithmetic.Point.Window.Sampling.chronologicalIndex_second 260 i

/-- The common step uses the original stream, physical slice and retained table row. -/
lemma commonIndex_matches_original (position : Fin 34) :
    let common := commonIndex position
    let original := chronologicalIndex position
    common.stream.val = original.stream.val ∧ common.logical.val = original.logical.val ∧
      common.start = original.start ∧ common.row.val = original.row.val ∧
      common.activeWidth = original.lowerWidth + 1 := by
  dsimp only
  rw [commonIndex_eq]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  all_goals
    by_cases full : (chronologicalIndex position).full
    all_goals
      simp only [Arithmetic.Point.Window.Sampling.WindowIndex.start,
        Arithmetic.Point.Window.Sampling.WindowIndex.activeWidth,
        Nat.FixedWidth.Window.Chronology.activeWidth,
        WindowIndex.start, WindowIndex.lowerWidth, full, ↓reduceIte]
      unfold WindowIndex.full at full
      omega

/-- The common capacity cap and both original address groups agree at every paid row. -/
lemma commonIndex_query_widths (position : Fin 34) :
    (commonIndex position).queryLowWidth width = (chronologicalIndex position).lowWidth ∧
      (commonIndex position).queryHighRemaining width =
        (chronologicalIndex position).highRemaining := by
  have active := (commonIndex_matches_original position).2.2.2.2
  simp only [Arithmetic.Point.Window.Sampling.WindowIndex.queryHighRemaining,
    Arithmetic.Point.Window.Sampling.WindowIndex.queryLowWidth,
    Arithmetic.Point.Window.Sampling.WindowIndex.lowWidth,
    Arithmetic.Point.Window.Sampling.WindowIndex.lowerWidth,
    active, WindowIndex.lowerWidth, WindowIndex.lowWidth, WindowIndex.highRemaining]
  split <;> decide

/-- The actual paid builder receives the original signed-table row at every common step. -/
lemma commonIndex_paid_row (position : Fin 34) :
    (Arithmetic.Point.Window.Source.originalWindowTableRow
      (scalarWidth := 256) (commonIndex position)).val = (chronologicalIndex position).row.val := by
  rw [commonIndex_eq]
  by_cases first : (chronologicalIndex position).stream.val = 0
  all_goals
    simp only [Arithmetic.Point.Window.Source.originalWindowTableRow,
      Arithmetic.Point.Window.Source.signedRowIndex, WindowIndex.row, first, bne_iff_ne]
    split_ifs <;> first | rfl | contradiction

/-- The shared sparse bank has no extra selector systems at capacity 256. -/
lemma commonBank_width : (Arithmetic.Point.Window.encoding 256).width = 854 := by
  rw [Arithmetic.Point.Window.encoding_width]
  decide

private lemma commonFrame_width : (Arithmetic.Point.Frame.encoding 256).width = 839 := by
  rw [Arithmetic.Point.Frame.encoding_width]
  decide

/-- Both original stream flags and all used physical address positions agree. -/
lemma commonDigit_wire (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (digit : Fin (width + 1)) :
    (Arithmetic.Point.Window.digitBit 256 stream width bounded digit).wire.val =
      (Enable.digitBit stream width bounded digit).wire.val := by
  rw [Arithmetic.Point.Window.digitBit_wire, Enable.digitBit_wire, commonFrame_width,
    MAU.Inversion.SharedEEA.Scanned.p256_encoding_width]
  split_ifs <;> rfl

/-- The actual mask selector prefix borrows the same fifteen original scan-pool systems. -/
lemma commonPool_wire (position : Fin 15) :
    (Arithmetic.Point.Window.poolPrefixBit 256 position).wire.val =
      (poolPrefixBit position).wire.val := by
  rw [Arithmetic.Point.Window.poolPrefixBit_wire, poolPrefixBit_wire]
  have within : position.val < Arithmetic.Point.Window.poolWordWidth 256 :=
    position.isLt.trans_le (by decide)
  rw [ite_eq_left within]
  have inputWidth : (MAU.Inversion.SharedEEA.encoding 256).width = 559 := by
    rw [MAU.Inversion.SharedEEA.encoding_width]
    decide
  rw [inputWidth]

/-- Both 256-bit phase/reset mask targets keep the original physical lane for every bit. -/
lemma commonMask_wires (index : Fin 256) :
    (Arithmetic.Point.Window.pointBit 256
        (Arithmetic.Point.Frame.numeratorBit 256 index)).wire.val =
          (pointBit (Frame.numeratorBit index)).wire.val ∧
      (Arithmetic.Point.Window.pointBit 256
        (Arithmetic.Point.Frame.work1Bit 256 index)).wire.val =
          (pointBit (Frame.work1Bit index)).wire.val := by
  constructor
  · rw [Arithmetic.Point.Window.pointBit_wire, pointBit_wire,
      Arithmetic.Point.Frame.numeratorBit_wire, Frame.numeratorBit_wire,
      MAU.Inversion.SharedEEA.Scanned.p256_encoding_width]
  · rw [Arithmetic.Point.Window.pointBit_wire, pointBit_wire,
      Arithmetic.Point.Frame.work1Bit_wire, Frame.work1Bit_wire]

/-- The normal selector retains its physical wire between the two coherent stream flags. -/
lemma commonNormal_wire :
    (Arithmetic.Point.Window.pointBit 256 (Arithmetic.Point.Frame.normalBit 256)).wire.val =
      (pointBit Frame.normalBit).wire.val := by
  rw [Arithmetic.Point.Window.pointBit_wire, pointBit_wire,
    Arithmetic.Point.Frame.normalBit_wire, Frame.normalBit_wire,
    MAU.Inversion.SharedEEA.Scanned.p256_encoding_width]

private def stepWidths : List Nat :=
  (Arithmetic.Point.Window.Sampling.schedule 260).map fun i => i.activeWidth

private lemma stepWidth_count (value : Nat) :
    stepWidths.count value =
      32 * (if 16 = value then 1 else 0) + 2 * (if 4 = value then 1 else 0) := by
  let hit := fun n : Nat => if n = value then 1 else 0
  have count (xs : List Nat) : xs.count value = (xs.map hit).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.count_cons, ih, hit, Nat.add_comm]
  rw [count, stepWidths, List.map_map]
  exact Arithmetic.Point.Window.Sampling.schedule_width_sum 260 hit

/-- Each actual round contains 32 full windows and both original four-bit high tails. -/
lemma commonIndex_round_count : stepWidths.count 16 = 32 ∧ stepWidths.count 4 = 2 := by
  rw [stepWidth_count, stepWidth_count]
  decide

/-- Three identical chronological rounds therefore use 96 full and six four-bit windows. -/
lemma commonIndex_three_round_count :
    (stepWidths ++ stepWidths ++ stepWidths).count 16 = 96 ∧
      (stepWidths ++ stepWidths ++ stepWidths).count 4 = 6 := by
  obtain ⟨full, tail⟩ := commonIndex_round_count
  simp [List.count_append, full, tail]

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
