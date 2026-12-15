/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Word.Zero
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Preparation
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Support.Wires

/-!
# Zero columns of parallel and sequential Hadamards on the same physical word

These identities compare matrices, rather than identifying circuit syntax.
The selected column must be zero at the actual preparation boundary. Every
other physical coordinate and the arbitrary external reference are retained.
No reset, placement, event or resource statement is inferred by these lemmas.
-/


namespace QuantumAlg.QuantumFourierTransform.Semiclassical.Window

noncomputable section

open Execution EncodedBit.WindowLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}

/-- The original word positions transported by the complete ordered physical wire equality. -/
def placedWordWires (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire) :
    Fin width ↪ Fin ctx.systemCount :=
  (wordPosition target distinct).trans
    (positionsOfEqualWires physical.toQuantum ctx.quantumLayout same).toEmbedding

/-- Every transported selected position is the same original qubit. -/
lemma placedWordWires_qubits (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (index : Fin width) :
    (ctx.quantumLayout.wire (placedWordWires physical same target distinct index)).dimension = 2 :=
  congrArg QuantumWire.dimension
    (wireAtCorrespondingPosition physical.toQuantum ctx.quantumLayout same
      (target.bit index).wire)

/-- The actual unselected systems agree in both coordinate presentations. -/
lemma placedWordWires_complement_eq_iff (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (row column : physical.toQuantum.Basis) :
    physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) row =
      physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) column ↔
      (bankCoordinates (placedWordWires physical same target distinct)
        (placedWordWires_qubits physical same target distinct)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row)).2 =
      (bankCoordinates (placedWordWires physical same target distinct)
        (placedWordWires_qubits physical same target distinct)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column)).2 := by
  let positions := positionsOfEqualWires physical.toQuantum ctx.quantumLayout same
  let coordinates := basisOfEqualWires physical.toQuantum ctx.quantumLayout same
  let wires := placedWordWires physical same target distinct
  rw [bankCoordinates_complement_eq_iff]
  constructor
  · intro unchanged position outside
    obtain ⟨original, rfl⟩ := positions.surjective position
    have originalOutside : original ∉ Finset.univ.map (wordPosition target distinct) := by
      intro present
      obtain ⟨index, _, selected⟩ := Finset.mem_map.mp present
      apply outside
      apply (physicalBankEmbedding_member wires (positions original)).mpr
      exact ⟨index, congrArg positions selected⟩
    have originalSame := congrFun unchanged ⟨original, Finset.mem_compl.mpr originalOutside⟩
    apply Fin.ext
    exact (basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same row original).trans
      ((congrArg Fin.val originalSame).trans
        (basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same column original).symm)
  · intro unchanged
    funext original
    have outside : positions original.val ∉ (physicalBankEmbedding wires).selection := by
      intro present
      obtain ⟨index, selected⟩ :=
        (physicalBankEmbedding_member wires (positions original.val)).mp present
      apply (Finset.mem_compl.mp original.property)
      exact Finset.mem_map.mpr
        ⟨index, Finset.mem_univ index, positions.injective selected⟩
    have runtimeSame := unchanged (positions original.val) outside
    apply Fin.ext
    exact (basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same row
      original.val).symm.trans ((congrArg Fin.val runtimeSame).trans
        (basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same column original.val))

/-- The two actual H implementations have the same zero column, including the whole reference. -/
lemma window_word_preparation_zero_column {totalBits : Nat}
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (ports : Ports ctx totalBits width)
    (sameSelected : ports.wires = placedWordWires physical same target distinct)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (row column : physical.toQuantum.Basis) (rowReference columnReference : Reference.Index)
    (zero : (referenceBankCoordinates ports.wires ports.qubits Reference
      (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column, columnReference)).1 =
        Partner.zeroBits width) :
    (UnitaryOperator.prodTensor
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical .empty target distinct)).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row, rowReference)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column, columnReference) =
      preparationOperator ports environment Reference
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row, rowReference)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column, columnReference) := by
  have runtimeZero := (Source.window_source_bank_zero_iff ports.wires ports.qubits
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column)).mp zero
  have originalZero (index : Fin width) : column (target.bit index).wire = 0 := by
    have actual := congrArg Fin.val (runtimeZero index)
    rw [sameSelected] at actual
    apply Fin.ext
    exact (basisOfEqualWires_value physical.toQuantum ctx.quantumLayout same column
      (target.bit index).wire).symm.trans actual
  have complement :
      physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) row =
        physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) column ↔
      (bankCoordinates ports.wires ports.qubits
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row)).2 =
      (bankCoordinates ports.wires ports.qubits
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column)).2 := by
    have actual := placedWordWires_complement_eq_iff physical same target distinct row column
    rw [bankCoordinates_complement_eq_iff] at actual
    rw [bankCoordinates_complement_eq_iff, sameSelected]
    exact actual
  have remainder :
      (referenceBankCoordinates ports.wires ports.qubits Reference
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row, rowReference)).2 =
      (referenceBankCoordinates ports.wires ports.qubits Reference
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column, columnReference)).2 ↔
      physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) row =
        physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) column ∧
        rowReference = columnReference := by
    change ((bankCoordinates ports.wires ports.qubits
      (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row)).2, rowReference) =
      ((bankCoordinates ports.wires ports.qubits
      (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column)).2, columnReference) ↔ _
    simp only [Prod.mk.injEq, ← complement]
  rw [unitaryOperator_prodTensor_identity, Matrix.kroneckerMap_apply, Matrix.one_apply,
    unitaryOfEqualWires_matrix]
  change (wordHadamardProgram physical .empty target distinct).matrix environment
      ((basisOfEqualWires physical.toQuantum ctx.quantumLayout same).symm
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same row))
      ((basisOfEqualWires physical.toQuantum ctx.quantumLayout same).symm
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout same column)) *
      (if rowReference = columnReference then 1 else 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    wordHadamardProgram_zero_column physical target distinct environment row column originalZero,
    window_preparation_zero_column ports environment Reference _ _ zero]
  simp only [remainder]
  by_cases physicalSame : physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition target distinct)) row =
      physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) column <;>
    by_cases referenceSame : rowReference = columnReference <;>
      simp [physicalSame, referenceSame]

end

end QuantumAlg.QuantumFourierTransform.Semiclassical.Window
