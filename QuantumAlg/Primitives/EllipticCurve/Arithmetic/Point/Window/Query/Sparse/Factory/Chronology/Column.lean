/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Domain

/-! # The actual sparse column at an arbitrary chronological row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source

noncomputable section

private abbrev chronologicalStep {scalarWidth : Nat}
    (position : ChronologicalPosition scalarWidth) : Sampling.WindowIndex (scalarWidth + 4) :=
  Sampling.chronologicalIndex (scalarWidth + 4) position

private def chronologicalMathData {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (control work : Bool) (address : Address) :
    FixedWindowColumnMathData witness.curve
      (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
      (originalCompleteBranch scalarWidth) :=
  let index := Sampling.chronologicalIndex (scalarWidth + 4) position
  { point := originalWindowPoint witness index
    first := sparsePrefixAffine witness value branch position.val
    selected := originalWindowSelectedData witness branch index
    selection := originalWindowSelected (scalarWidth + 4)
    addend := originalWindowAddend (totalBits := scalarWidth + 4) witness branch
    offset := (rawOffsetAffineData witness value).2.toGroupPoint
    branch := branch
    step := position
    control := control
    work := work
    address := address }

private def chronologicalRawDigit {capacity totalBits : Nat}
    (index : Sampling.WindowIndex totalBits) (raw : Raw capacity) :
    Fin (2 ^ (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1)) :=
  let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
  let selector := Window.selector capacity index.stream width (index.queryAddressBound capacity)
  RuntimeTable.index ((streamBit capacity index.stream).get raw)
    (selector.addressLabelAt width 0 (by omega) 0 (by omega) raw)

private lemma chronological_current_point {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits count : Nat} {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity}
    {Branch : Type} (physical : Call.Sparse.Parameters params capacity ctx)
    (math : FixedWindowColumnMathData curve count Branch)
    (index : Sampling.WindowIndex totalBits) (sameStream : physical.stream = index.stream)
    (sameWidth : physical.width = index.queryHighRemaining capacity +
      index.queryLowWidth capacity) :
    math.currentPoint physical =
      (chronologicalRawDigit index (math.initial physical)).val • math.point := by
  rw [math.currentPoint_eq_at physical _ (index.queryAddressBound capacity) sameWidth]
  simp only [FixedWindowColumnMathData.currentPointAt, FixedWindowColumnMathData.runtimeIndexAt,
    sameStream, selector_root, chronologicalRawDigit]

private lemma chronological_enabled_value {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits count : Nat} {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity}
    {Branch : Type} (physical : Call.Sparse.Parameters params capacity ctx)
    (math : FixedWindowColumnMathData curve count Branch)
    (index : Sampling.WindowIndex totalBits) (sameStream : physical.stream = index.stream)
    (sameWidth : physical.width = index.queryHighRemaining capacity +
      index.queryLowWidth capacity) :
    math.enabled physical = decide ((chronologicalRawDigit index (math.initial physical)).val
      ≠ 0) :=
  (math.enabled_eq_at physical _ (index.queryAddressBound capacity) sameWidth).trans
    (by
      dsimp only [FixedWindowColumnMathData.enabledAt]
      rw [sameStream]
      rw [runtime_digit_enabled_eq_index]
      apply Bool.decide_congr
      simp only [selector_root, chronologicalRawDigit])

attribute [local irreducible] sparsePrefixAffine Sampling.chronologicalIndex

private lemma chronological_numerical_domain {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value)
    (branch : originalCompleteBranch scalarWidth)
    (good : originalFirstGoodEvent witness value branch = true)
    (position : ChronologicalPosition scalarWidth) (control work : Bool) (address : Address)
    (sameStream : physical.stream =
      (chronologicalStep (scalarWidth := scalarWidth) position).stream)
    (sameWidth : physical.width =
      (chronologicalStep (scalarWidth := scalarWidth) position).queryHighRemaining capacity +
        (chronologicalStep (scalarWidth := scalarWidth) position).queryLowWidth capacity)
    (store : Store ctx)
    (values :
      let index := chronologicalStep (scalarWidth := scalarWidth) position
      TableFrame.TableValue witness.curve table
        (signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index)) store)
    (matched :
      let index := chronologicalStep (scalarWidth := scalarWidth) position
      let math := chronologicalMathData witness value branch position control work address
      chronologicalRawDigit index (math.initial physical) =
        originalWindowQueryDigit branch index capacity) :
    let math := chronologicalMathData witness value branch position control work address
    NumericalBasisDomain physical table math store := by
  intro math
  let index : Sampling.WindowIndex (scalarWidth + 4) :=
    chronologicalStep (scalarWidth := scalarWidth) position
  have tableValues := original_window_logical_table_value witness index table store values
  refine numerical_basis_domain_of_fields physical table math store tableValues ?_ ?_ ?_ ?_ ?_
  · exact (math.admissible_iff).mpr
      (original_first_offset_group_facts witness value domain branch good).1
  · exact sparse_prefix_affine_group witness value branch position.val position.isLt.le domain good
  · exact originalWindowSelectedData_group witness large branch index
  · intro active
    have represented := original_window_branch_represented_of_digit witness large branch
      index (chronologicalRawDigit index (math.initial physical)) matched active
    exact represented.trans (chronological_current_point physical math index sameStream
      sameWidth).symm
  · exact (chronological_enabled_value physical math index sameStream sameWidth).trans
      (original_window_branch_enabled_of_digit branch index
        (chronologicalRawDigit index (math.initial physical)) matched)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
