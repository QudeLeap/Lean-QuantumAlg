/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Complement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Set

/-! # The actual selected feed yields the original seeded point label on each coherent column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def sparse_seeded_label_of_feed_complement
    {params : Arithmetic.Sparse.Parameters} {capacity totalBits width : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bounded : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (positions : ∀ bit, ports.wires bit =
      physical.windowPlacement.position
        (((Enable.layout capacity stream width bounded).source.bit bit).wire))
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (suffix : Extra capacity) (column : ctx.register.Index)
    (complement : (bankCoordinates ports.wires ports.qubits
        (Seed.basis physical (Seed.seeded physical input numerator flags (address, suffix)))).2 =
      (bankCoordinates ports.wires ports.qubits column).2) :=
  let layout := QubitLayout.canonical (encoding capacity).width
  let embedding := basisOfEqualWires layout.toQuantum ctx.quantumLayout physical.sameWires
  let target := (Enable.layout capacity stream width bounded).source
  let distinct := (Enable.layout capacity stream width bounded).source_injective
  let seeded := Seed.seeded physical input numerator flags (address, suffix)
  let initial := layout.basisEquiv.symm ((encoding capacity).encode seeded)
  let retained := placed_word_complement_to_original layout physical.sameWires target distinct
    ports positions (embedding initial) column complement
  let outside := layout.toQuantum.restrictComplementBasis
    (Finset.univ.map (wordPosition target distinct))
  let sameOutside : outside initial = outside (embedding.symm column) :=
    (congrArg outside (embedding.symm_apply_apply initial)).symm.trans retained
  PLift.up (sparse_seeded_label_of_original_complement physical stream bounded input numerator
    flags address suffix column sameOutside)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
