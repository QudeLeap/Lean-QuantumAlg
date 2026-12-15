/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Util.Nat.FixedWidth.Window.Chronology.Widths

/-! # Exact reset widths for both actual chronological source streams -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open scoped BigOperators
open QuantumAlg.Nat.FixedWidth.Window

/-- Removing then restoring the independent enable recovers every actual active bit. -/
lemma windowIndex_activeWidth {totalBits : Nat} (index : WindowIndex totalBits) :
    index.lowerWidth + 1 = Chronology.activeWidth totalBits 16 index.logical.val := by
  have positive := index.activeWidth_positive
  change index.activeWidth - 1 + 1 = index.activeWidth
  omega

/-- Either actual chronological stream uses every exponent position once in total width. -/
lemma chronological_stream_activeWidth (totalBits : Nat) (stream : Fin 2) :
    (∑ position : Fin (windowCount totalBits),
      ((WindowIndex.mk stream position.rev).lowerWidth + 1)) = totalBits := by
  calc
    _ = ∑ position : Fin (windowCount totalBits),
        Chronology.activeWidth totalBits 16
          (Chronology.logical (windowCount totalBits) position).val := by
      apply Finset.sum_congr rfl
      intro position _
      exact windowIndex_activeWidth _
    _ = totalBits := Chronology.chronological_activeWidth_sum totalBits 16 (by decide)

/-- The genuine paired schedule has exactly twice the exponent capacity in active resets. -/
lemma chronological_paired_activeWidth (totalBits : Nat) :
    (∑ position : Fin (windowCount totalBits + windowCount totalBits),
      ((chronologicalIndex totalBits position).lowerWidth + 1)) = totalBits + totalBits := by
  rw [Fin.sum_univ_add (a := windowCount totalBits) (b := windowCount totalBits)]
  simp only [chronologicalIndex_first, chronologicalIndex_second]
  exact congrArg₂ (fun first second : Nat => first + second)
    (chronological_stream_activeWidth totalBits 0) (chronological_stream_activeWidth totalBits 1)

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
