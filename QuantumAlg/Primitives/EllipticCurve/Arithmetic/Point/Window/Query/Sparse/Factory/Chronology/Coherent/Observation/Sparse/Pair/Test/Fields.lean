/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Same.PairColumns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Frequency

/-! # Recorded Kraus fields, finite amplitudes and restriction to the two selected rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private structure RecordedPairFields (Mask Returned : Type) (R : Register) where
  finite : Fintype Mask
  record : Mask → Returned
  operator : Mask → HilbertOperator R

private def recorded_kraus_entries {Original Returned Mask : Type}
    [Fintype Original] [Fintype Returned] [maskFinite : Fintype Mask] {R : Register}
    {input : ExecutionState Original R} {output : ExecutionState Returned R}
    (observed : AlignedMeasuredColumn (Outcome := Mask) input output) (entry : Original) :
    RecordedPairFields Mask Returned R :=
  let kernel := observed.kernel
  @RecordedPairFields.mk Mask Returned R maskFinite (kernel.record entry) (kernel.operator entry)

private lemma admissible_pair_row {Row : Type} (admitted : Row → Prop) {left right : Row}
    (goodLeft : admitted left) (goodRight : admitted right) (row : Row)
    (selected : row = left ∨ row = right) : admitted row := by
  rcases selected with same | same
  · exact same.symm ▸ goodLeft
  · exact same.symm ▸ goodRight

private lemma restrict_pair_fiber {Row : Type} {P : Row → Prop} {left right : Row}
    (first : P left) (last : P right) (fiber : Row → Row → Prop)
    (verified : ∀ row col, P row → P col → PLift (fiber row col)) :
    ∀ row col, (row = left ∨ row = right) → (col = left ∨ col = right) → fiber row col :=
  fun row col firstIn lastIn =>
    (verified row col (admissible_pair_row P first last row firstIn)
      (admissible_pair_row P first last col lastIn)).down

private structure FiniteMaskAmplitudes (Mask : Type) where
  finite : Fintype Mask
  amplitude : Mask → ℂ
  normalized : letI := finite; ∑ mask, ‖amplitude mask‖ ^ 2 = 1

private def finite_mask_amplitudes {Mask : Type} [finite : Fintype Mask]
    (amplitude : Mask → ℂ) (normalized : ∑ mask, ‖amplitude mask‖ ^ 2 = 1) :
    FiniteMaskAmplitudes Mask :=
  @FiniteMaskAmplitudes.mk Mask finite amplitude normalized

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
