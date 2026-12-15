/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard.Transport

/-! # Complete source labels from the actual placed Hadamard complement. -/

namespace QuantumAlg.EncodedBit.WindowLookup
open Execution EncodedBit
noncomputable section

lemma complete_word_basis {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} (physical : QubitLayout encoding.width) (word : Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire) (first : Data)
    (second : physical.toQuantum.Basis)
    (same : physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition word distinct))
        (physical.basisEquiv.symm (encoding.encode first)) =
      physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition word distinct)) second) :
    ∃ value : Fin (2 ^ width),
      physical.basisEquiv.symm (encoding.encode (resultSetConstant word value first)) = second := by
  let value : Fin (2 ^ width) :=
    ⟨Nat.ofBits (fun index => finTwoEquiv (Fin.cast rfl (second (word.bit index).wire))),
      Nat.ofBits_lt_two_pow _⟩
  refine ⟨value, ?_⟩
  apply wordBasis_eq_of_coordinates physical word distinct
  · intro index
    rw [encodedPhysicalBit, resultSetConstant_get word distinct]
    have chosen : value.val.testBit index.val =
        finTwoEquiv (Fin.cast rfl (second (word.bit index).wire)) :=
      Nat.testBit_ofBits_lt _ index.val index.isLt
    apply Fin.ext
    change (finTwoEquiv.symm (value.val.testBit index.val)).val = _
    rw [chosen]
    exact congrArg Fin.val (finTwoEquiv.symm_apply_apply
      (Fin.cast rfl (second (word.bit index).wire)))
  · exact (resultSetConstant_complement physical word distinct value first).trans same

lemma placed_h_complement {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (environment : OracleModel.empty.Interpretation) (initial : Data) (value : ctx.register.Index)
    (nonzero : (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical .empty word distinct)).matrix
      environment value
      (basisOfEqualWires physical.toQuantum ctx.quantumLayout same
        (physical.basisEquiv.symm (encoding.encode initial))) ≠ 0) :
    physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition word distinct))
      (physical.basisEquiv.symm (encoding.encode initial)) =
    physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition word distinct))
      ((basisOfEqualWires physical.toQuantum ctx.quantumLayout same).symm value) := by
  let coordinates := basisOfEqualWires physical.toQuantum ctx.quantumLayout same
  rw [unitaryOfEqualWires_matrix] at nonzero
  change (wordHadamardProgram physical .empty word distinct).matrix
    environment (coordinates.symm value)
    (coordinates.symm (coordinates (physical.basisEquiv.symm (encoding.encode initial)))) ≠ 0
      at nonzero
  rw [Equiv.symm_apply_apply, wordHadamardProgram_matrix_entry] at nonzero
  by_contra different
  have unequal : physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition word distinct)) (coordinates.symm value) ≠
    physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition word distinct))
      (physical.basisEquiv.symm (encoding.encode initial)) := Ne.symm different
  exact nonzero (by rw [ite_eq_right unequal, mul_zero])

end
end QuantumAlg.EncodedBit.WindowLookup
