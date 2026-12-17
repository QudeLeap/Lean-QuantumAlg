/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard.Source
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports

/-! # The placed word complement has its original finite coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma placed_inverse_coordinate {leftCount rightCount : Nat}
    (left : QuantumLayout leftCount) (right : QuantumLayout rightCount)
    (same : left.wires = right.wires) (label : right.Basis) (index : Fin leftCount) :
    ((basisOfEqualWires left right same).symm label index).val =
      (label (positionsOfEqualWires left right same index)).val := by
  have coordinate := basisOfEqualWires_value left right same
    ((basisOfEqualWires left right same).symm label) index
  simpa only [Equiv.apply_symm_apply] using coordinate.symm

private lemma placed_word_complement_to_original {Data : Type}
    {encoding : BinaryLabelEncoding Data} {active totalBits : Nat}
    {ctx : RuntimeCtx .quantum} (layout : QubitLayout encoding.width)
    (same : layout.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding active) (distinct : Function.Injective fun i => (target.bit i).wire)
    (ports : Ports ctx totalBits active)
    (positions : ∀ bit, ports.wires bit =
      positionsOfEqualWires layout.toQuantum ctx.quantumLayout same (target.bit bit).wire)
    (left right : ctx.register.Index)
    (complement : (bankCoordinates ports.wires ports.qubits left).2 =
      (bankCoordinates ports.wires ports.qubits right).2) :
    layout.toQuantum.restrictComplementBasis (Finset.univ.map (wordPosition target distinct))
        ((basisOfEqualWires layout.toQuantum ctx.quantumLayout same).symm left) =
      layout.toQuantum.restrictComplementBasis (Finset.univ.map (wordPosition target distinct))
        ((basisOfEqualWires layout.toQuantum ctx.quantumLayout same).symm right) := by
  funext index
  let wire := positionsOfEqualWires layout.toQuantum ctx.quantumLayout same
  have outside : wire index.val ∉ (physicalBankEmbedding ports.wires).selection := by
    intro member
    obtain ⟨bit, chosen⟩ := (physicalBankEmbedding_member ports.wires _).mp member
    have selectedWire : (target.bit bit).wire = index.val :=
      wire.injective ((positions bit).symm.trans chosen)
    have placed : wordPosition target distinct bit = index.val := selectedWire
    exact (Finset.mem_compl.mp index.property) (Finset.mem_map.mpr
      ⟨bit, Finset.mem_univ _, placed⟩)
  have equal := (bankCoordinates_complement_eq_iff ports.wires ports.qubits left right).mp
    complement (wire index.val) outside
  apply Fin.ext
  change ((basisOfEqualWires layout.toQuantum ctx.quantumLayout same).symm left index.val).val =
    ((basisOfEqualWires layout.toQuantum ctx.quantumLayout same).symm right index.val).val
  exact (placed_inverse_coordinate layout.toQuantum ctx.quantumLayout same left index.val).trans
    ((congrArg Fin.val equal).trans
      (placed_inverse_coordinate layout.toQuantum ctx.quantumLayout same right index.val).symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
