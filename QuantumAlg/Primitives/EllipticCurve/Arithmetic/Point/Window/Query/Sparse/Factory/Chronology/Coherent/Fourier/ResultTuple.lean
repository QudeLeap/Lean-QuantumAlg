/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.OutcomeBits

/-! # Every chronological measurement tuple is determined by its actual individual bits -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open QuantumFourierTransform.Semiclassical

noncomputable section

private def outcomeBlockAt : (widths : List Nat) → (position : Fin widths.length) →
    WindowOutcomeBits widths → Bits (widths.get position)
  | [], position, _ => Fin.elim0 position
  | width :: remaining, position, tuple =>
      Fin.cases (motive := fun index => Bits ((width :: remaining).get index))
        tuple.1 (fun tail => outcomeBlockAt remaining tail tuple.2) position

private lemma window_outcome_tuple_ext {widths : List Nat}
    (before after : WindowOutcomeBits widths)
    (each : ∀ position : Fin widths.length, ∀ bit : Fin (widths.get position),
      tupleCoordinates (widths.get position) (outcomeBlockAt widths position before) bit =
        tupleCoordinates (widths.get position) (outcomeBlockAt widths position after) bit) :
    before = after := by
  induction widths with
  | nil =>
      change Unit at before after
      exact @Subsingleton.elim Unit inferInstance before after
  | cons width remaining inductionHypothesis =>
      apply Prod.ext
      · apply tupleCoordinates_injective width
        funext bit
        exact each 0 bit
      · apply inductionHypothesis
        intro position bit
        exact each position.succ bit

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
