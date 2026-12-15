/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Column

/-! # Physical rows at an arbitrary original sparse window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables Window.Source

noncomputable section

private def sparsePrefixBlank {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat) : Raw capacity :=
  let current := sparsePrefixAffine witness value branch processed
  Seed.blank (coordinateWord witness.curve current.x) (coordinateWord witness.curve current.y)
    (false, (false, false)) (0, 0)

private def chronologicalRowMathData {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : ctx.register.Index) :=
  let raw := physicalRaw physical basis
  chronologicalMathData witness value branch position raw.1.2.1 raw.1.2.2.2 raw.2.1

private lemma chronological_row_math_basis {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (control work : Bool) (address : Address) :
    let math := chronologicalMathData witness value branch position control work address
    chronologicalRowMathData physical witness value branch position
      (Seed.basis physical (math.initial physical)) = math := by
  simp only [chronologicalRowMathData, physicalRaw_basis, FixedWindowColumnMathData.initial,
    affineSeed_flags, chronologicalMathData]
  rfl

private def ChronologicalDigitMatches {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : ctx.register.Index) : Prop :=
  let index : Sampling.WindowIndex (scalarWidth + 4) :=
    chronologicalStep (scalarWidth := scalarWidth) position
  @chronologicalRawDigit capacity (scalarWidth + 4) index (physicalRaw physical basis) =
    originalWindowQueryDigit branch index capacity

private def ChronologicalRowDomain {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (store : Store ctx) (basis : ctx.register.Index) : Prop :=
  numericalInputDomain physical table
    (chronologicalRowMathData physical witness value branch position basis) store basis

private def ChronologicalBasisMatches {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : ctx.register.Index) : Prop :=
  let math := chronologicalRowMathData physical witness value branch position basis
  basis = Seed.basis physical (math.initial physical)

private lemma chronological_domain_from_matched_row {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value)
    (branch : originalCompleteBranch scalarWidth)
    (good : originalFirstGoodEvent witness value branch = true)
    (position : ChronologicalPosition scalarWidth)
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
    (basis : ctx.register.Index)
    (matched : ChronologicalDigitMatches physical branch position basis)
    (same : ChronologicalBasisMatches physical witness value branch position basis) :
    ChronologicalRowDomain physical table witness value branch position store basis := by
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  let raw := physicalRaw physical basis
  let math := chronologicalRowMathData physical witness value branch position basis
  have basisEq : basis = Seed.basis physical (math.initial physical) := same
  have rawEq : raw = math.initial physical :=
    (congrArg (physicalRaw physical) basisEq).trans (physicalRaw_basis physical _)
  have digit : chronologicalRawDigit index (math.initial physical) =
      originalWindowQueryDigit branch index capacity :=
    (congrArg (chronologicalRawDigit index) rawEq).symm.trans matched
  have numeric := chronological_numerical_domain physical table witness large value domain branch
    good position raw.1.2.1 raw.1.2.2.2 raw.2.1 sameStream sameWidth store values digit
  exact (congrArg (fun column => numericalInputDomain physical table math store column) basisEq).mpr
    numeric


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
