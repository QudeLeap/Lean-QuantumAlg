/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Correctness
import all QuantumAlg.Util.EllipticCurve.Representation

/-! # Exact terminal affine labels for fixed real mask data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve

noncomputable section

private def maskedAffineBasis {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (point : AffinePoint curve.curve)
    (flags : Frame.Controls) (tail : Address × Extra capacity) :
    ctx.register.Index :=
  Seed.basis physical (Seed.blank (coordinateWord curve point.x) (coordinateWord curve point.y)
    flags tail)

private lemma blank_numerator_word (capacity : Nat) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (tail : Address × Extra capacity) :
    Frame.numerator (Seed.blank input numerator flags tail).1 = numerator := rfl

private lemma blank_input_word (capacity : Nat) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (tail : Address × Extra capacity) :
    Frame.work2 (Seed.blank input numerator flags tail).1 = input :=
  Inversion.Normal.Readout.blank_work2 capacity input numerator flags

private lemma masked_affine_basis_injective {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (flags : Frame.Controls) (tail : Address × Extra capacity) :
    Function.Injective (fun point => maskedAffineBasis physical curve point flags tail) := by
  intro left right same
  have raw := physical_basis_injective physical same
  have x := congrArg (fun value : Raw capacity => Frame.work2 value.1) raw
  have y := congrArg (fun value : Raw capacity => Frame.numerator value.1) raw
  rw [blank_input_word, blank_input_word] at x
  rw [blank_numerator_word, blank_numerator_word] at y
  exact AffinePoint.ext_coordinates left right
    ((ClassicalRoutines.EllipticCurve.Add.Native.coordinateWord_eq_iff curve left.x right.x).mp x)
    ((ClassicalRoutines.EllipticCurve.Add.Native.coordinateWord_eq_iff curve left.y right.y).mp y)

private lemma masked_affine_pair_same_group {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (curve : CurveSpec capacity)
    (flags : Frame.Controls) (tail : Address × Extra capacity) (Reference : Register)
    (left right : AffinePoint curve.curve) (leftRef rightRef : Reference.Index) :
    ((maskedAffineBasis physical curve left flags tail, leftRef) :
        (ctx.register.prod Reference).Index) =
      (maskedAffineBasis physical curve right flags tail, rightRef) ↔
      left.toGroupPoint = right.toGroupPoint ∧ leftRef = rightRef := by
  constructor
  · intro equal
    have same := masked_affine_basis_injective physical curve flags tail
      (congrArg Prod.fst equal)
    exact ⟨congrArg AffinePoint.toGroupPoint same, congrArg Prod.snd equal⟩
  · rintro ⟨group, ref⟩
    exact Prod.ext (congrArg
      (fun point => maskedAffineBasis physical curve point flags tail)
      (AffinePoint.toGroupPoint_injective group)) ref

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
