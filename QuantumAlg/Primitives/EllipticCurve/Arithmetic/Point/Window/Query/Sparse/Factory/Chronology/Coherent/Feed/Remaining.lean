/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Column
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Segments

/-! # The selected feed retains each actual unconsumed source coordinate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma source_segment_suffix_coordinate (before active later : Nat)
    (label : (Qubits (before + (active + later))).Index) (bit : Fin later) :
    (BinaryBasis.bigEndianEquiv later).symm (segmentPartition before active later label).2.2 bit =
      (BinaryBasis.bigEndianEquiv (before + (active + later))).symm label
        (Fin.natAdd before (Fin.natAdd active bit)) := by
  let first := (prodEquiv (m := before) (n := active + later)).symm label
  let last := (prodEquiv (m := active) (n := later)).symm first.2
  have original : label = prodEquiv (first.1, prodEquiv (last.1, last.2)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [original, window_source_segmentPartition_prod,
    BinaryBasis.bigEndianEquiv_prod_right, BinaryBasis.bigEndianEquiv_prod_right]

private lemma selected_feed_saved_suffix {ctx : RuntimeCtx .quantum}
    {totalBits before active later : Nat} {S : Register}
    (ports : Ports ctx totalBits active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index) (Reference : Register)
    (input : (ctx.register.prod (S.prod Reference)).Index)
    (clear : (bankCoordinates ports.wires ports.qubits input.1).1 = Partner.zeroBits active)
    (bit : Fin later) :
    let partition := coordinates.trans (segmentPartition before active later)
    let fed := selectedFeedBasis ports partition Reference input
    let position := Fin.natAdd before (Fin.natAdd active bit)
    (BinaryBasis.bigEndianEquiv (before + (active + later))).symm (coordinates fed.2.1) position =
      (BinaryBasis.bigEndianEquiv (before + (active + later))).symm
        (coordinates input.2.1) position := by
  intro partition fed position
  have kept := (selected_feed_column_coordinates ports partition Reference input clear).2.1
  have suffix := congrArg (fun entry => entry.2.2) kept
  change (segmentPartition before active later (coordinates fed.2.1)).2.2 =
    (segmentPartition before active later (coordinates input.2.1)).2.2 at suffix
  rw [← source_segment_suffix_coordinate, ← source_segment_suffix_coordinate, suffix]

private lemma selected_digit_of_still_unconsumed {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (current original : S.Index)
    (same : ∀ bit : Fin active,
      let coordinate := Fin.natAdd before (Fin.castAdd later bit)
      (BinaryBasis.bigEndianEquiv (before + (active + later))).symm
          (coordinates current) coordinate =
        (BinaryBasis.bigEndianEquiv (before + (active + later))).symm
          (coordinates original) coordinate) :
    (segmentPartition before active later (coordinates current)).1 =
      (segmentPartition before active later (coordinates original)).1 := by
  apply (BinaryBasis.bigEndianEquiv active).symm.injective
  funext bit
  rw [window_source_segmentPartition_coordinate, window_source_segmentPartition_coordinate]
  exact same bit

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
