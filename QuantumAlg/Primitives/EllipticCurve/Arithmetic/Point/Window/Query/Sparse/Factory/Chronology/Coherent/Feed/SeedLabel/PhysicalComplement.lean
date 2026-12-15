/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Complement

/-! # An original sparse digit write preserves the actual unselected physical wires -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma original_word_complement_to_placed {Data : Type}
    {encoding : BinaryLabelEncoding Data} {active totalBits : Nat}
    {ctx : RuntimeCtx .quantum} (layout : QubitLayout encoding.width)
    (same : layout.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding active) (distinct : Function.Injective fun i => (target.bit i).wire)
    (ports : Ports ctx totalBits active)
    (positions : ∀ bit, ports.wires bit =
      positionsOfEqualWires layout.toQuantum ctx.quantumLayout same (target.bit bit).wire)
    (left right : layout.toQuantum.Basis)
    (complement : layout.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) left =
      layout.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) right) :
    let placed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
    (bankCoordinates ports.wires ports.qubits (placed left)).2 =
      (bankCoordinates ports.wires ports.qubits (placed right)).2 := by
  intro placed
  apply (bankCoordinates_complement_eq_iff ports.wires ports.qubits _ _).mpr
  intro position outside
  let wire := positionsOfEqualWires layout.toQuantum ctx.quantumLayout same
  let original := wire.symm position
  have paired : wire original = position := wire.apply_symm_apply position
  have absent : original ∉ Finset.univ.map (wordPosition target distinct) := by
    intro selected
    obtain ⟨bit, _, bitAt⟩ := Finset.mem_map.mp selected
    have matched : (target.bit bit).wire = original := bitAt
    apply outside
    apply (physicalBankEmbedding_member ports.wires position).mpr
    exact ⟨bit, (positions bit).trans ((congrArg wire matched).trans paired)⟩
  have originalSame := congrFun complement ⟨original, Finset.mem_compl.mpr absent⟩
  apply Fin.ext
  rw [← paired]
  exact (basisOfEqualWires_value layout.toQuantum ctx.quantumLayout same left original).trans
    ((congrArg Fin.val originalSame).trans
      (basisOfEqualWires_value layout.toQuantum ctx.quantumLayout same right original).symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
