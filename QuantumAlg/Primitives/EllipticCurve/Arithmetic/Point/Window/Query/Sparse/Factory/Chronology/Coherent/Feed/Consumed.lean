/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Remaining

/-! # A fed window leaves the old consumed coordinates in place and blanks the actual new slice -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma source_segment_prefix_coordinate (before active later : Nat)
    (label : (Qubits (before + (active + later))).Index) (bit : Fin before) :
    (BinaryBasis.bigEndianEquiv before).symm (segmentPartition before active later label).2.1 bit =
      (BinaryBasis.bigEndianEquiv (before + (active + later))).symm label
        (Fin.castAdd (active + later) bit) := by
  let first := (prodEquiv (m := before) (n := active + later)).symm label
  let last := (prodEquiv (m := active) (n := later)).symm first.2
  have original : label = prodEquiv (first.1, prodEquiv (last.1, last.2)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [original, window_source_segmentPartition_prod, BinaryBasis.bigEndianEquiv_prod_left]

private lemma selected_feed_saved_prefix {ctx : RuntimeCtx .quantum}
    {totalBits before active later : Nat} {S : Register}
    (ports : Ports ctx totalBits active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index) (Reference : Register)
    (input : (ctx.register.prod (S.prod Reference)).Index)
    (clear : (bankCoordinates ports.wires ports.qubits input.1).1 = Partner.zeroBits active)
    (bit : Fin before) :
    let partition := coordinates.trans (segmentPartition before active later)
    let fed := selectedFeedBasis ports partition Reference input
    let position := Fin.castAdd (active + later) bit
    (BinaryBasis.bigEndianEquiv (before + (active + later))).symm (coordinates fed.2.1) position =
      (BinaryBasis.bigEndianEquiv (before + (active + later))).symm
        (coordinates input.2.1) position := by
  intro partition fed position
  have kept := (selected_feed_column_coordinates ports partition Reference input clear).2.1
  have retained := congrArg (fun entry => entry.2.1) kept
  change (segmentPartition before active later (coordinates fed.2.1)).2.1 =
    (segmentPartition before active later (coordinates input.2.1)).2.1 at retained
  rw [← source_segment_prefix_coordinate, ← source_segment_prefix_coordinate, retained]

private lemma selected_feed_blanks_consumed_slice {ctx : RuntimeCtx .quantum}
    {totalBits before active later : Nat} {S : Register}
    (ports : Ports ctx totalBits active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index) (Reference : Register)
    (input : (ctx.register.prod (S.prod Reference)).Index)
    (clear : (bankCoordinates ports.wires ports.qubits input.1).1 = Partner.zeroBits active)
    (bit : Fin active) :
    let partition := coordinates.trans (segmentPartition before active later)
    let fed := selectedFeedBasis ports partition Reference input
    let position := Fin.natAdd before (Fin.castAdd later bit)
    (BinaryBasis.bigEndianEquiv (before + (active + later))).symm (coordinates fed.2.1) position =
      tupleCoordinates active (Partner.zeroBits active) bit := by
  intro partition fed position
  have observed := (selected_feed_column_coordinates ports partition Reference input clear).2.1
  have current := congrArg Prod.fst observed
  change (segmentPartition before active later (coordinates fed.2.1)).1 =
    binaryEquiv active (Partner.zeroBits active) at current
  rw [← window_source_segmentPartition_coordinate, current]
  rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
