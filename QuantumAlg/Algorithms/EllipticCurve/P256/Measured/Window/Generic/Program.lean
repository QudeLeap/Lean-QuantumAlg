/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # Literal P-256 specialization of the common paid window program -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Query.Sparse.Sequence

private lemma p256_width : Arithmetic.Sparse.width SparseInstance.parameters ≤ 256 := by decide

private lemma p256_odd : Arithmetic.Sparse.modulus SparseInstance.parameters % 2 = 1 :=
  (congrArg (fun p => p % 2) SparseInstance.modulus_eq).trans modulus_odd

private lemma p256_nontrivial : 1 < Arithmetic.Sparse.modulus SparseInstance.parameters := by
  rw [SparseInstance.modulus_eq]
  decide

private abbrev Prepared (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) :=
  chronologicalPreparedContext base 256 256 empty

private abbrev Retained (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) :=
  chronologicalRetainedContext base 256 256 empty

private abbrev CommonWindowEncoding := Arithmetic.Point.Window.encoding 256

private lemma p256RetainedWires (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) :
    (QubitLayout.canonical CommonWindowEncoding.width).toQuantum.wires =
      (Retained base empty).quantumLayout.wires :=
  (Arithmetic.Point.Window.Factory.Prepared.sameWires base 256 256
    (SmallOrder.Preparation.windowBaseCount 256) empty).trans
    (windowResultSameWires (Prepared base empty) 521)

private def retainedMaskPosition (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (bit : EncodedBit CommonWindowEncoding) : Fin (Retained base empty).systemCount :=
  positionsOfEqualWires (QubitLayout.canonical CommonWindowEncoding.width).toQuantum
    (Retained base empty).quantumLayout (p256RetainedWires base empty) bit.wire

private lemma retainedMaskPosition_identity (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (bit : EncodedBit CommonWindowEncoding) :
    ((Retained base empty).quantumLayout.wire (retainedMaskPosition base empty bit)).identity =
      bit.wire.val :=
  congrArg QuantumWire.identity
    ((wireAtCorrespondingPosition _ _ (p256RetainedWires base empty) bit.wire).trans
      (QubitLayout.toQuantum_wire _ _))

private def numeratorMask (index : Fin 256) : EncodedBit CommonWindowEncoding :=
  Arithmetic.Point.Window.pointBit 256 (Arithmetic.Point.Frame.numeratorBit 256 index)

private def correctionMask (index : Fin 256) : EncodedBit CommonWindowEncoding :=
  Arithmetic.Point.Window.pointBit 256 (Arithmetic.Point.Frame.work1Bit 256 index)

/-- The two actual resident mask words retain every original P-256 bit identity. -/
lemma p256ResidentMaskWires (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (index : Fin 256) :
    ((Retained base empty).quantumLayout.wire
      (retainedMaskPosition base empty (numeratorMask index))).identity =
        (pointBit (Frame.numeratorBit index)).wire.val ∧
    ((Retained base empty).quantumLayout.wire
      (retainedMaskPosition base empty (correctionMask index))).identity =
        (pointBit (Frame.work1Bit index)).wire.val :=
  ⟨(retainedMaskPosition_identity base empty (numeratorMask index)).trans
      (commonMask_wires index).1,
    (retainedMaskPosition_identity base empty (correctionMask index)).trans
      (commonMask_wires index).2⟩

/-- The two original mask words permit their independent parallel updates in the retained bank. -/
lemma p256ResidentMask_disjoint (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (first second : Fin 256) :
    retainedMaskPosition base empty (numeratorMask first) ≠
      retainedMaskPosition base empty (correctionMask second) := by
  intro same
  have placed := (positionsOfEqualWires _ _ (p256RetainedWires base empty)).injective same
  have r := congrArg Fin.val placed
  simp only [numeratorMask, correctionMask, Arithmetic.Point.Window.pointBit_wire] at r
  exact Arithmetic.Point.WordPort.bit_ports_disjoint 256 .numerator .work1 (by decide)
    first second (Fin.ext r)

private def p256StepData (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (position : Fin 34) : BankScopeProgramData SparseInstance.parameters 256 34
      ((commonIndex position).queryHighRemaining 256) ((commonIndex position).queryLowWidth 256)
      (Prepared base empty) :=
  chronologicalBankProgramData base 256 256 empty SparseInstance.parameters p256_width p256_odd
    p256_nontrivial (commonIndex position)

/-- The literal table builder in every common step uses the same original signed row. -/
lemma p256CommonStep_row (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (position : Fin 34) :
    (p256StepData base empty position).row.val = (chronologicalIndex position).row.val :=
  commonIndex_paid_row position

/-- The actual retained context has the original 854 quantum systems. -/
lemma p256CommonWindows_systems (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) :
    (Retained base empty).systemCount = 854 := by
  let prepared := Prepared base empty
  have source := Arithmetic.Point.Window.Factory.Prepared.sameWires base 256 256
    (SmallOrder.Preparation.windowBaseCount 256) empty
  have same := source.trans (windowResultSameWires prepared 521)
  have sizes := congrArg List.length same
  simpa only [QuantumLayout.wires_length, commonBank_width] using sizes.symm

private def p256StepPorts (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (position : Fin 34) :=
  retainedWindowPorts (p256StepData base empty position) 260 (commonIndex position).start
    (chronological_window_within (commonIndex position) 256)

private lemma p256SplitWidth (position : Fin 34) :
    (commonIndex position).queryHighRemaining 256 + (commonIndex position).queryLowWidth 256 =
      (chronologicalIndex position).lowerWidth := by
  have widths := commonIndex_query_widths position
  exact (congrArg₂ Nat.add widths.2 widths.1).trans (chronologicalIndex position).addressWidth

private lemma p256DigitPlacement {stream other : Fin 2} {span namedSpan : Nat}
    (sameStream : stream = other) (sameSpan : span = namedSpan)
    (bounded : span ≤ 15) (namedBounded : namedSpan ≤ 15) (digit : Fin (span + 1)) :
    (Arithmetic.Point.Window.digitBit 256 stream span bounded digit).wire.val =
      (Enable.digitBit other namedSpan namedBounded
        (digit.cast (congrArg (· + 1) sameSpan))).wire.val := by
  subst other
  subst namedSpan
  exact commonDigit_wire stream span bounded digit

/-- Every actual reset/readout port uses the original physical flag or address wire. -/
lemma p256CommonStep_wire (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (position : Fin 34)
    (digit : Fin ((commonIndex position).queryHighRemaining 256 +
      (commonIndex position).queryLowWidth 256 + 1)) :
    ((Retained base empty).quantumLayout.wire
      ((p256StepPorts base empty position).wires digit)).identity =
      (Enable.digitBit (chronologicalIndex position).stream (chronologicalIndex position).lowerWidth
        (chronologicalIndex position).lowerWidth_bound
        (digit.cast (congrArg (· + 1) (p256SplitWidth position)))).wire.val := by
  let data := p256StepData base empty position
  let resident := retainWindowBankData data 260
  let physical := (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum
  let port := Arithmetic.Point.Window.digitBit 256 data.stream _ data.bounded digit
  have actual := (wireAtCorrespondingPosition physical (Retained base empty).quantumLayout
    resident.same port.wire).trans (QubitLayout.toQuantum_wire _ _)
  have stream : (commonIndex position).stream = (chronologicalIndex position).stream :=
    Fin.ext (commonIndex_matches_original position).1
  exact (congrArg QuantumWire.identity actual).trans
    (p256DigitPlacement stream (p256SplitWidth position) data.bounded
      (chronologicalIndex position).lowerWidth_bound digit)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
