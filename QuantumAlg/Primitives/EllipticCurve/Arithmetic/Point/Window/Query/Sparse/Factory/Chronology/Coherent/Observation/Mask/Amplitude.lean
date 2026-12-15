/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Rows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Frequencies

/-! # The actual arithmetic weight is unchanged by separating the recorded readouts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumFourierTransform.Semiclassical

noncomputable section

private lemma arithmetic_mask_amplitude_of_tags {Index : Type}
    (mask : Index → Type) (width : Index → Nat) (amplitude : ∀ index, mask index → ℂ)
    (indices : List Index) (raw : ChronologicalMasks
      (fun index => mask index × Bits (width index)) indices) :
    arithmeticMaskAmplitude (fun index pair => amplitude index pair.1) indices raw =
      arithmeticMaskAmplitude amplitude indices (chronologicalMaskTags mask width indices raw).2 :=
  by
    induction indices with
    | nil => rfl
    | cons index rest ih =>
        let tail := chronologicalMaskTags mask width rest raw.2
        change amplitude index raw.1.1 *
            arithmeticMaskAmplitude (fun current pair => amplitude current pair.1) rest raw.2 =
          amplitude index raw.1.1 * arithmeticMaskAmplitude amplitude rest tail.2
        rw [ih raw.2]

private def ReindexedMaskTagsAgree {Index : Type}
    (mask : Index → Type) (width : Index → Nat) (indices : List Index)
    (selected : ChronologicalMasks (fun index => mask index × Bits (width index))
      indices → ChronologicalMasks mask indices) : Prop :=
  ∀ raw, (chronologicalMaskTags mask width indices raw).2 = selected raw

private lemma reindexed_arithmetic_mask_amplitude {Index : Type}
    (mask : Index → Type) (width : Index → Nat) (amplitude : ∀ index, mask index → ℂ)
    (indices : List Index)
    (selected : ChronologicalMasks (fun index => mask index × Bits (width index))
      indices → ChronologicalMasks mask indices)
    (same : ReindexedMaskTagsAgree mask width indices selected) (raw : ChronologicalMasks
      (fun index => mask index × Bits (width index)) indices) :
    arithmeticMaskAmplitude (fun index pair => amplitude index pair.1) indices raw =
      arithmeticMaskAmplitude amplitude indices (selected raw) :=
  (arithmetic_mask_amplitude_of_tags mask width amplitude indices raw).trans
    (congrArg (arithmeticMaskAmplitude amplitude indices) (same raw))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
