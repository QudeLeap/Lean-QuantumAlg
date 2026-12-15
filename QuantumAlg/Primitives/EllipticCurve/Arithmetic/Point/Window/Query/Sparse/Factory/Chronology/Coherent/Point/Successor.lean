/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Advance.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row

/-! # Original sparse numerical coordinates at the next chronological prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private def chronologicalPointSuccessorRaw {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (basis : ctx.register.Index) : Raw capacity :=
  let raw := physicalRaw physical basis
  let next := sparsePrefixAffine witness offset branch (position.val + 1)
  Seed.blank (coordinateWord witness.curve next.x) (coordinateWord witness.curve next.y)
    (Inputs.firstDivisionControls raw.1.2.1 raw.1.2.2.2) (raw.2.1, 0)

private def chronologicalPointSuccessor {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (Reference : Register) (basis : (ctx.register.prod Reference).Index) :
    (ctx.register.prod Reference).Index :=
  (Seed.basis physical (chronologicalPointSuccessorRaw physical witness offset branch position
    basis.1), basis.2)

private lemma chronological_point_prediction_successor
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (offsetLegal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (Reference : Register) (basis : (ctx.register.prod Reference).Index) :
    pointVectorPrediction physical
        (chronologicalRowMathData physical witness offset branch position basis.1)
        Reference basis.2 =
      Inputs.originalPointWordAmplitude capacity •
        (NormalizedVector.ket
          (chronologicalPointSuccessor physical witness offset branch position Reference basis) :
            HilbertVector (ctx.register.prod Reference)) := by
  let raw := physicalRaw physical basis.1
  change _ = Inputs.originalPointWordAmplitude capacity •
    Call.Sparse.Division.vector physical
      (chronologicalPointSuccessorRaw physical witness offset branch position basis.1)
      (Reference := Reference) basis.2
  exact chronological_point_vector_next_prefix physical witness offset branch
    position raw.1.2.1 raw.1.2.2.2 raw.2.1 offsetLegal good large Reference basis.2

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
