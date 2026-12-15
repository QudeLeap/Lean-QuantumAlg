/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.CutLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance

/-! # All actual cuts identify a single original finite source word and a cleared prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def pairedSourceCoordinates (width : Nat) :
    (PairedWindowSource width).Index ≃ (Qubits (width + width)).Index :=
  pairedLabelEquiv width (width + width) rfl

private lemma paired_source_coordinates_cast (total width : Nat) (same : width = total + total) :
    (pairedLabelEquiv total width same).trans
      (finCongr (congrArg (Nat.pow 2) same)) = pairedSourceCoordinates total := by
  subst width
  rfl

private def sourceCutAt (width processed : Nat) (original : (PairedWindowSource width).Index) :=
  canonicalCutLabel (pairedSourceCoordinates width)
    (chronologicalSourceOffset width processed) original

private lemma original_cut_at_position {width : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount width))
    (original current : (PairedWindowSource width).Index)
    (seen : current = sourceCutAt width position.val original) :
    CutLabel (chronologicalCutCoordinates capacity position) (windowSourceStart position)
      original current := by
  subst current
  let same := window_source_widths capacity position
  have explain := cut_label_width_cast (chronologicalCutCoordinates capacity position) same
    (windowSourceStart position) original (sourceCutAt width position.val original)
  have placed := paired_source_coordinates_cast width _ same
  apply explain.mp
  rw [placed, ← chronological_source_offset_at position]
  exact canonical_cut_label_spec (pairedSourceCoordinates width) _ original

private lemma next_cut_at_position {width : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount width))
    (original current : (PairedWindowSource width).Index)
    (seen : CutLabel (chronologicalCutCoordinates capacity position)
      (windowSourceStart position + windowSourceWidth capacity position) original current) :
    current = sourceCutAt width (position.val + 1) original := by
  let same := window_source_widths capacity position
  have explain := cut_label_width_cast (chronologicalCutCoordinates capacity position) same
    (windowSourceStart position + windowSourceWidth capacity position) original current
  have moved := explain.mpr seen
  rw [paired_source_coordinates_cast width _ same, ← chronological_source_offset_next capacity
    position] at moved
  exact cut_label_eq_canonical (pairedSourceCoordinates width) _ original current moved

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
