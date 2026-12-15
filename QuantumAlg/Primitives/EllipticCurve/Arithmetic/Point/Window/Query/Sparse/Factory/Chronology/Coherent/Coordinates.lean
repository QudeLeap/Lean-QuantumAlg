/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Partner.Prefix
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Partition.Cast
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Partition.Segments
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Partition.Stream

/-! # The selected source digit reads the original stream's real chronological positions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {ctx : RuntimeCtx .quantum} {totalBits active before later : Nat}
  (ports : Ports ctx totalBits active)
  (within : before + (active + later) = totalBits + totalBits)
  (start : before = if ports.stream.val = 0 then ports.start else totalBits + ports.start)

include start in
private lemma contiguous_positions_match_stream :
    castPositions within (segmentPositions before active later) = streamPositions ports := by
  apply Function.Embedding.ext
  intro index
  apply Fin.ext
  change before + index.val = (streamPositions ports index).val
  rw [window_source_streamPositions_val, start]

include start in
private lemma selected_segment_label
    (label : ((Qubits totalBits).prod (Qubits totalBits)).Index) :
    (segmentPartition before active later
        (pairedLabelEquiv totalBits _ within label)).1 =
      (pairedPartition totalBits (streamPositions ports) label).1 := by
  have selected := window_sourcePaired_cast_selected totalBits _ within
    (segmentPositions before active later) label
  have canonical := window_sourcePartition_segment_selected before active later
    (pairedLabelEquiv totalBits _ within label)
  rw [contiguous_positions_match_stream ports within start] at selected
  exact canonical.symm.trans selected.symm

private def selectedStreamLabel
    (label : ((Qubits totalBits).prod (Qubits totalBits)).Index) : (Qubits totalBits).Index :=
  if ports.stream.val = 0 then label.1 else label.2

include start in
private lemma selected_segment_input_prefix
    (label : ((Qubits totalBits).prod (Qubits totalBits)).Index) :
    let whole := (binaryEquiv totalBits).symm (selectedStreamLabel ports label)
    let current := (binaryEquiv active).symm
      (segmentPartition before active later (pairedLabelEquiv totalBits _ within label)).1
    Partner.prefixBits (active + ports.start) (by have := ports.within; omega) whole =
      Partner.blockBits ports.start active
        (Partner.prefixBits ports.start (by have := ports.within; omega) whole) current := by
  intro whole current
  apply Partner.prefixBits_append
  intro bit
  change tupleCoordinates active
      ((binaryEquiv active).symm
        (segmentPartition before active later (pairedLabelEquiv totalBits _ within label)).1) bit =
    tupleCoordinates totalBits whole (ports.position bit)
  rw [selected_segment_label ports within start label]
  simp only [tupleCoordinates, Equiv.apply_symm_apply]
  have original : binaryEquiv totalBits whole = selectedStreamLabel ports label :=
    (binaryEquiv totalBits).apply_symm_apply _
  rw [original]
  change (BinaryBasis.bigEndianEquiv active).symm
      (labelPartition (streamPositions ports) (pairedSource label.1 label.2)).1 bit =
    (BinaryBasis.bigEndianEquiv totalBits).symm (selectedStreamLabel ports label)
      (ports.position bit)
  conv_rhs => rw [BinaryBasis.bigEndianEquiv_symm_value]
  exact window_sourcePartition_stream ports label.1 label.2 bit

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
