/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Placed

/-! # The actual selected bank label addresses the original chronological row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open Window.Source

noncomputable section

private abbrev rowAddressWidth {totalBits : Nat} (index : Sampling.WindowIndex totalBits)
    (capacity : Nat) :=
  Nat.add (index.queryHighRemaining capacity) (index.queryLowWidth capacity)

private def original_selected_digit_domain {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (index : Sampling.WindowIndex totalBits)
    (ports : Ports ctx totalBits (Nat.succ (rowAddressWidth index capacity)))
    (placements : ∀ bit, ports.wires bit = physical.windowPlacement.position
      ((digitBit capacity index.stream (rowAddressWidth index capacity)
        (index.queryAddressBound capacity) bit).wire))
    (branch : ((Qubits totalBits).prod (Qubits totalBits)).Index) (raw : Raw capacity)
    (digits : binaryEquiv (Nat.succ (rowAddressWidth index capacity))
        (bankCoordinates ports.wires ports.qubits (Seed.basis physical raw)).1 =
      originalWindowQueryDigit branch index capacity) :=
  let native := actual_query_digit_of_placed_basis physical index.stream
    (index.queryAddressBound capacity) ports raw placements
  let sameRaw := congrArg (chronologicalRawDigit index) (physicalRaw_basis physical raw)
  PLift.up (sameRaw.trans (native.trans digits))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
