/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Coordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Coordinates

/-! # The actual selected paired partition has the original signed-row address -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Window.Source

noncomputable section

private lemma tuple_coordinate_from_label (width : Nat) (label : (Qubits width).Index)
    (bit : Fin width) :
    tupleCoordinates width ((binaryEquiv width).symm label) bit =
      (BinaryBasis.bigEndianEquiv width).symm label bit :=
  congrArg (fun value => (BinaryBasis.bigEndianEquiv width).symm value bit)
    ((binaryEquiv width).apply_symm_apply label)

private lemma actual_source_bit_value {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active) (bit : Fin active) :
    (ports.sourceBit bit).val = totalBits - 1 - (ports.start + bit.val) := by
  change totalBits - (ports.start + bit.val + 1) = _
  omega

private def selected_segment_coordinate {ctx : RuntimeCtx .quantum}
    {totalBits active before later : Nat} (ports : Ports ctx totalBits active)
    (within : before + (active + later) = totalBits + totalBits)
    (start : before = if ports.stream.val = 0 then ports.start else totalBits + ports.start)
    (branch : ((Qubits totalBits).prod (Qubits totalBits)).Index) (bit : Fin active) :=
  let digit := (segmentPartition before active later (pairedLabelEquiv _ _ within branch)).1
  let raw := tuple_coordinate_from_label active digit bit
  let segment := selected_segment_label ports within start branch
  let moved := congrArg (fun value => (BinaryBasis.bigEndianEquiv active).symm value bit) segment
  let actual := window_sourcePartition_stream ports branch.1 branch.2 bit
  let position := actual_source_bit_value ports bit
  let value : (Qubits totalBits).Index :=
    if ports.stream.val = 0 then branch.1 else branch.2
  let phased := congrArg (fun power => finTwoEquiv.symm (value.val.testBit power)) position
  PLift.up (raw.trans (moved.trans (actual.trans phased)))

private abbrev selectedDigitWidth {totalBits : Nat} (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) : Nat :=
  index.queryHighRemaining capacity + index.queryLowWidth capacity + 1

private def selected_segment_original_table_digit {ctx : RuntimeCtx .quantum}
    {totalBits capacity before later : Nat} (index : Sampling.WindowIndex totalBits)
    (ports : Ports ctx totalBits (selectedDigitWidth index capacity))
    (within : before + (selectedDigitWidth index capacity + later) = totalBits + totalBits)
    (start : before = if ports.stream.val = 0 then ports.start else totalBits + ports.start)
    (sameStream : ports.stream = index.stream) (sameStart : ports.start = index.start)
    (branch : ((Qubits totalBits).prod (Qubits totalBits)).Index) :=
  let active := selectedDigitWidth index capacity
  let digit := (segmentPartition before active later (pairedLabelEquiv _ _ within branch)).1
  let original := (chronological_query_digit_of_coordinates branch index capacity
    ((binaryEquiv active).symm digit) (by
      intro bit
      let coordinate := (selected_segment_coordinate ports within start branch bit).down
      simpa only [active, digit, selectedDigitWidth, sameStream, sameStart,
        apply_ite Fin.val] using coordinate)).down
  PLift.up (((binaryEquiv active).apply_symm_apply digit).symm.trans original)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
