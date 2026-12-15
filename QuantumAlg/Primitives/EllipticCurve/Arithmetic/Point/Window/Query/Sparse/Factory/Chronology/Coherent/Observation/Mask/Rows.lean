/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.OutcomeBits

/-! # Exact chronological branch outcomes separate retained Fourier bits and arithmetic paths -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumFourierTransform.Semiclassical
open scoped BigOperators

noncomputable section

private def ChronologicalMasks {Index : Type} (mask : Index → Type) : List Index → Type
  | [] => Unit
  | index :: rest => mask index × ChronologicalMasks mask rest

@[instance_reducible] private def chronologicalMaskFintype {Index : Type} {mask : Index → Type}
    (finite : ∀ index, Fintype (mask index)) :
    (indices : List Index) → Fintype (ChronologicalMasks mask indices)
  | [] => inferInstanceAs (Fintype Unit)
  | index :: rest =>
      letI := finite index
      letI := chronologicalMaskFintype finite rest
      inferInstanceAs (Fintype (mask index × ChronologicalMasks mask rest))

@[instance_reducible] private def chronologicalFrequencyFintype :
    (widths : List Nat) → Fintype (WindowOutcomeBits widths)
  | [] => inferInstanceAs (Fintype Unit)
  | width :: rest =>
      letI := chronologicalFrequencyFintype rest
      inferInstanceAs (Fintype (Bits width × WindowOutcomeBits rest))

private def interchangePair {A B C D : Type} : ((A × B) × (C × D)) ≃ ((B × C) × (A × D))
    where
  toFun row := ((row.1.2, row.2.1), (row.1.1, row.2.2))
  invFun row := ((row.2.1, row.1.1), (row.1.2, row.2.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def chronologicalMaskTags {Index : Type} (mask : Index → Type) (width : Index → Nat) :
    (indices : List Index) →
      ChronologicalMasks (fun index => mask index × Bits (width index)) indices ≃
        WindowOutcomeBits (indices.map width) × ChronologicalMasks mask indices
  | [] =>
      ⟨fun _ => ((), ()), fun _ => (), fun _ => rfl, fun pair => by
        change Unit × Unit at pair
        rcases pair with ⟨⟨⟩, ⟨⟩⟩
        rfl⟩
  | index :: rest =>
      ((Equiv.refl (mask index × Bits (width index))).prodCongr
        (chronologicalMaskTags mask width rest)).trans interchangePair

private def arithmeticMaskAmplitude {Index : Type} {mask : Index → Type}
    (amplitude : ∀ index, mask index → ℂ) :
    (indices : List Index) → ChronologicalMasks mask indices → ℂ
  | [], _ => 1
  | index :: rest, outcomes => amplitude index outcomes.1 *
      arithmeticMaskAmplitude amplitude rest outcomes.2

private lemma arithmetic_mask_mass {Index : Type} {mask : Index → Type}
    (finite : ∀ index, Fintype (mask index))
    (amplitude : ∀ index, mask index → ℂ)
    (whole : ∀ index, letI := finite index
      ∑ outcome : mask index, ‖amplitude index outcome‖ ^ 2 = 1)
    (indices : List Index) :
    letI := chronologicalMaskFintype finite indices
    ∑ outcome : ChronologicalMasks mask indices,
      ‖arithmeticMaskAmplitude amplitude indices outcome‖ ^ 2 = 1 := by
  induction indices with
  | nil =>
      change (∑ _outcome : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
      simp
  | cons index rest inductionHypothesis =>
      exact @norm_sq_of_recorded_product (mask index) (ChronologicalMasks mask rest)
        (finite index) (chronologicalMaskFintype finite rest) (amplitude index)
        (fun _ => arithmeticMaskAmplitude amplitude rest) (whole index)
        (fun _ => inductionHypothesis)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
