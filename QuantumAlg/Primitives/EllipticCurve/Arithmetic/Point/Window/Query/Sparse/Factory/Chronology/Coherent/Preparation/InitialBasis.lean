/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Support

/-! # The real retained offset supplies the initial affine basis of both admissible branches -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source

noncomputable section

private def affinePrefixRaw {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (processed : Nat) : Raw capacity :=
  let point := sparsePrefixAffine witness offset branch processed
  clearedPointLabel (coordinateWord witness.curve point.x) (coordinateWord witness.curve point.y)

private lemma affine_prefix_raw_initial {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth)
    (legal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true) :
    originalOffsetBlank offset = affinePrefixRaw witness offset branch 0 := by
  let write (point : AffinePoint witness.curve.curve) :=
    clearedPointLabel (coordinateWord witness.curve point.x)
      (coordinateWord witness.curve point.y)
  have initial := sparse_prefix_affine_zero witness offset branch legal good
  exact (rawOffsetAffineData_spec witness offset legal).2.2.2.trans
    (congrArg write initial.symm)

private lemma prepared_raw_reads_offset {base : RuntimeCtx .quantum}
    {capacity scalarWidth count : Nat} (empty : base.quantumWires = [])
    (store : Store (Factory.Prepared.context base capacity scalarWidth count empty)) :
    Factory.Prepared.label base capacity scalarWidth count empty store =
      originalOffsetBlank (store.read (Factory.Prepared.offsetRead base capacity scalarWidth
        count empty)) := rfl

private lemma paid_prepared_raw_initial {base : RuntimeCtx .quantum}
    {capacity scalarWidth count : Nat} (empty : base.quantumWires = [])
    (store : Store (Factory.Prepared.context base capacity scalarWidth count empty))
    (witness : Input.Witness capacity scalarWidth)
    (branch : originalCompleteBranch scalarWidth)
    (legal : rawOffsetDomain witness (store.read
      (Factory.Prepared.offsetRead base capacity scalarWidth count empty)))
    (good : originalFirstGoodEvent witness (store.read
      (Factory.Prepared.offsetRead base capacity scalarWidth count empty)) branch = true) :
    Factory.Prepared.label base capacity scalarWidth count empty store =
      affinePrefixRaw witness (store.read (Factory.Prepared.offsetRead base capacity scalarWidth
        count empty)) branch 0 :=
  (prepared_raw_reads_offset empty store).trans (affine_prefix_raw_initial witness _ branch
    legal good)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
