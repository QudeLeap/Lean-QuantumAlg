/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Coordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.InitialBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ChronologicalLabel

/-! # The actual released physical labels have the original same-mask group fibers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma raw_point_basis_injective {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires) :
    Function.Injective (rawPointBasis (capacity := capacity) (ctx := ctx) wires) := by
  intro first last equal
  apply (encoding capacity).encode_injective
  let layout := QubitLayout.canonical (encoding capacity).width
  apply layout.basisEquiv.symm.injective
  exact (basisOfEqualWires layout.toQuantum ctx.quantumLayout wires).injective equal

private lemma canonical_affine_raw_injective {capacity : Nat} (curve : CurveSpec capacity) :
    Function.Injective (fun point : AffinePoint curve.curve =>
      clearedPointLabel (coordinateWord curve point.x) (coordinateWord curve point.y)) := by
  intro first last equal
  have x := congrArg (fun value : Raw capacity => Frame.work2 value.1) equal
  have y := congrArg (fun value : Raw capacity => Frame.numerator value.1) equal
  change Frame.work2 (Seed.blank _ _ _ _).1 = Frame.work2 (Seed.blank _ _ _ _).1 at x
  change Frame.numerator (Seed.blank _ _ _ _).1 =
    Frame.numerator (Seed.blank _ _ _ _).1 at y
  rw [blank_input_word, blank_input_word] at x
  rw [blank_numerator_word, blank_numerator_word] at y
  exact AffinePoint.ext_coordinates first last
    ((ClassicalRoutines.EllipticCurve.Add.Native.coordinateWord_eq_iff curve first.x last.x).mp x)
    ((ClassicalRoutines.EllipticCurve.Add.Native.coordinateWord_eq_iff curve first.y last.y).mp y)

private lemma terminal_outer_affine_fiber {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (left right : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (leftGood : originalFirstGoodEvent witness offset left = true)
    (rightGood : originalFirstGoodEvent witness offset right = true) :
    let width := scalarWidth + 4
    let count := Sampling.windowCount width + Sampling.windowCount width
    let problem := ECDLP.Canonical.problem witness.instanceData
    let seed := (rawOffsetAffineData witness offset).2.toGroupPoint
    rawPointBasis (capacity := capacity) wires (affinePrefixRaw witness offset left count) =
      rawPointBasis (capacity := capacity) wires (affinePrefixRaw witness offset right count) ↔
        groupLabel width problem seed left = groupLabel width problem seed right := by
  intro width count problem seed
  have raw := raw_point_basis_injective (capacity := capacity) (ctx := ctx) wires
  have placed := (raw.comp (canonical_affine_raw_injective witness.curve)).eq_iff
    (a := sparsePrefixAffine witness offset left count)
    (b := sparsePrefixAffine witness offset right count)
  exact placed.trans (sparse_complete_affine_fiber witness offset left right legal
    leftGood rightGood)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
