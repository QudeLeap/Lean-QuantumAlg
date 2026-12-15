/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.OutcomeBits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Widths
import all QuantumAlg.Util.FinPow.BitReverse

/-! # The real two-stream outcome blocks enumerate the original frequency pairs exactly once -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumFourierTransform.Semiclassical
open Sampling

noncomputable section

private def chronologicalOutcomeWidths (totalBits capacity : Nat) :=
  (Sampling.schedule totalBits).map
    (fun index => index.queryHighRemaining capacity + index.queryLowWidth capacity + 1)

private lemma chronological_outcome_width_count (totalBits capacity : Nat) :
    windowBitCount (chronologicalOutcomeWidths totalBits capacity) = totalBits + totalBits := by
  rw [window_bit_count_eq_sum]
  simp only [chronologicalOutcomeWidths, Sampling.schedule, List.finRange,
    List.map_ofFn, Function.comp_def, List.sum_ofFn, WindowIndex.queryAddressWidth]
  exact chronological_paired_activeWidth totalBits

private def nativeFrequencyEquiv (width : Nat) : Fin (2 ^ width) ≃ Fin (2 ^ width) where
  toFun := qftReverseBits width
  invFun := qftReverseBits width
  left_inv := qftReverseBits_involutive width
  right_inv := qftReverseBits_involutive width

private def chronologicalFrequencyPairs (totalBits capacity : Nat) :
    WindowOutcomeBits (chronologicalOutcomeWidths totalBits capacity) ≃
      Fin (2 ^ totalBits) × Fin (2 ^ totalBits) :=
  let widths := chronologicalOutcomeWidths totalBits capacity
  let packed := chronologicalOutcomeBits widths
  let width := chronological_outcome_width_count totalBits capacity
  let flattened := packed.trans (binaryEquiv (windowBitCount widths))
  let byWidth := finCongr (congrArg (Nat.pow 2) width)
  let grouped := (prodEquiv (m := totalBits) (n := totalBits)).symm
  (((flattened.trans byWidth).trans grouped).trans
    ((nativeFrequencyEquiv totalBits).prodCongr (nativeFrequencyEquiv totalBits)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
