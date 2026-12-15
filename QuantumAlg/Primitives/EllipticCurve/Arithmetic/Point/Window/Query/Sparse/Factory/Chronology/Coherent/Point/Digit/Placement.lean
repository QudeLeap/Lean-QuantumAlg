/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Digit
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program

/-! # The inverse readout's digit is the same physical digit through both coordinate updates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity totalBits : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2)

private lemma placed_digit_get {width : Nat} (within : width ≤ 15)
    (bit : Fin (width + 1)) (state : Raw capacity) :
    ((Seed.basis physical state)
      (physical.windowPlacement.position (digitBit capacity stream width within bit).wire)).val =
        (finTwoEquiv.symm ((digitBit capacity stream width within bit).get state)).val := by
  let layout := QubitLayout.canonical (encoding capacity).width
  let target := digitBit capacity stream width within bit
  let index := layout.basisEquiv.symm ((encoding capacity).encode state)
  have retained := basisOfEqualWires_value layout.toQuantum ctx.quantumLayout physical.sameWires
    index target.wire
  have encoded := congrArg Fin.val (target.targetBasisEquiv_first state)
  exact retained.trans encoded

private lemma measured_digit_coordinate {width : Nat} (within : width ≤ 15)
    (ports : Ports ctx totalBits (width + 1)) (state : Raw capacity) (bit : Fin (width + 1))
    (position : ports.wires bit =
      physical.windowPlacement.position (digitBit capacity stream width within bit).wire) :
    tupleCoordinates (width + 1)
        (bankCoordinates ports.wires ports.qubits (Seed.basis physical state)).1 bit =
      finTwoEquiv.symm ((digitBit capacity stream width within bit).get state) := by
  apply Fin.ext
  have place := congrFun (bankCoordinates_values ports.wires ports.qubits (Seed.basis physical
    state))
    bit
  have values := congrArg Fin.val place
  exact values.trans ((congrArg (fun wire => ((Seed.basis physical state) wire).val)
    position).trans (placed_digit_get physical stream within bit state))

private lemma same_returned_measurement_digit {width : Nat} (within : width ≤ 15)
    (ports : Ports ctx totalBits (width + 1)) (first last : Raw capacity)
    (position : ∀ bit, ports.wires bit =
      physical.windowPlacement.position (digitBit capacity stream width within bit).wire)
    (flags : first.1.2 = last.1.2) (address : first.2.1 = last.2.1) :
    (bankCoordinates ports.wires ports.qubits (Seed.basis physical first)).1 =
      (bankCoordinates ports.wires ports.qubits (Seed.basis physical last)).1 := by
  apply tupleCoordinates_injective (width + 1)
  funext bit
  rw [measured_digit_coordinate physical stream within ports first bit (position bit),
    measured_digit_coordinate physical stream within ports last bit (position bit)]
  exact congrArg finTwoEquiv.symm
    (digit_get_of_same_flags_address capacity stream width within bit first last flags address)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
