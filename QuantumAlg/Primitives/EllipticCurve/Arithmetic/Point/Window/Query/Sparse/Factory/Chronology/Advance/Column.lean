/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Vector

/-! # The numerical column keeps the original complex coefficient and passive digit values -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private lemma point_vector_next_prefix {params : Arithmetic.Sparse.Parameters}
    {capacity count : Nat} {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity}
    {Branch : Type} (physical : Call.Sparse.Parameters params capacity ctx)
    (math : FixedWindowColumnMathData curve count Branch) (next : AffinePoint curve.curve)
    (matched : PrefixWordAgreement math next) (Reference : Register)
    (reference : Reference.Index) :
    pointVectorPrediction physical math Reference reference =
      Inputs.originalPointWordAmplitude capacity •
        Call.Sparse.Division.vector physical
          (Seed.blank (coordinateWord curve next.x) (coordinateWord curve next.y)
            (Inputs.firstDivisionControls math.control math.work) (math.address, 0))
          (Reference := Reference) reference := by
  unfold PrefixWordAgreement at matched
  simp only [pointVectorPrediction, matched]

private lemma chronological_point_vector_next_prefix {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (control work : Bool) (address : Address) (domain : rawOffsetDomain witness value)
    (good : originalFirstGoodEvent witness value branch = true)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (Reference : Register) (reference : Reference.Index) :
    let math := chronologicalMathData witness value branch position control work address
    let next := sparsePrefixAffine witness value branch (position.val + 1)
    pointVectorPrediction physical math Reference reference =
      Inputs.originalPointWordAmplitude capacity •
        Call.Sparse.Division.vector physical
          (Seed.blank (coordinateWord witness.curve next.x) (coordinateWord witness.curve next.y)
            (Inputs.firstDivisionControls control work) (address, 0))
          (Reference := Reference) reference :=
  point_vector_next_prefix physical _ _
    (sparse_chronological_output_words witness value branch position control work address
      domain good large) Reference reference

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
