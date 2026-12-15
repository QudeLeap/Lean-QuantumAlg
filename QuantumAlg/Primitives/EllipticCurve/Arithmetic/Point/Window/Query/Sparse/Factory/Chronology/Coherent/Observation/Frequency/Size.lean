/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Frequencies

/-! # The sparse outcome widths enumerate the full retained frequency pair -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma actual_chronological_outcome_widths (capacity scalarWidth : Nat) :
    (schedule (scalarWidth + 4)).map (pairedActualReadoutWidth capacity scalarWidth) =
      chronologicalOutcomeWidths (scalarWidth + 4) capacity := by
  unfold chronologicalOutcomeWidths
  apply List.map_congr_left
  intro index _
  change windowSourceWidth capacity (positionForWindowIndex index) = _
  unfold windowSourceWidth
  rw [chronologicalIndex_positionForWindowIndex]

private def sparseFrequencyPairSize (capacity scalarWidth : Nat) : WindowOutcomeBits
    ((schedule (scalarWidth + 4)).map (pairedActualReadoutWidth capacity scalarWidth)) ≃
      (Fin (2 ^ (scalarWidth + 4)) × Fin (2 ^ (scalarWidth + 4))) :=
  let same := actual_chronological_outcome_widths capacity scalarWidth
  let bits := Equiv.cast (congrArg WindowOutcomeBits same)
  bits.trans (chronologicalFrequencyPairs (scalarWidth + 4) capacity)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
