/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record

/-! # Complete physical placement and temporary-control Reference bridges. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Call Call.Sparse

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private lemma selected_basis (row : ctx.register.Index) :
    UnitaryCircuit.basisAt (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
      ctx.quantumLayout physical.windowPlacement.position physical.windowPlacement.dimensions row =
      (basisOfEqualWires (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires).symm row := by
  funext index
  apply Fin.ext
  have preserved := basisOfEqualWires_value
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum ctx.quantumLayout
    physical.sameWires
    ((basisOfEqualWires (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
      ctx.quantumLayout physical.sameWires).symm row) index
  rw [Equiv.apply_symm_apply] at preserved
  exact preserved

lemma placed_matrix (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (Control.placed capacity physical.frame.window program).matrix environment =
      (StoredPhase.nativeAt (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires program).matrix environment := by
  rw [Control.placed_matrix, StoredPhase.nativeAt, unitaryOfEqualWires_matrix]
  apply Subtype.ext
  ext row column
  refine (UnitaryCircuit.operatorAt_entry_of_surjective
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum ctx.quantumLayout
    physical.windowPlacement.position physical.windowPlacement.dimensions
    (positionsOfEqualWires _ _ physical.sameWires).surjective
    (program.matrix environment) row column).trans ?_
  rw [selected_basis, selected_basis]
  rfl

lemma native_reference (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) (initial final : Window.Raw capacity)
    (actual : program.applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode initial))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode final)))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt (encoding := Window.encoding capacity) (QubitLayout.canonical _)
          physical.sameWires program).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires initial,
          reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires final,
          reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    program environment initial final actual reference

private def vector (state : Window.Raw capacity) {Reference : Register}
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  (NormalizedVector.ket (R := ctx.register.prod Reference)
    (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference)).vec

private lemma placed_reference (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) (initial final : Window.Raw capacity)
    (actual : program.applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode initial))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode final)))
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      ((Control.placed capacity physical.frame.window program).matrix environment)
      (1 : UnitaryOperator Reference)).applyVec (vector physical initial reference) =
      vector physical final reference := by
  rw [placed_matrix physical]
  exact native_reference physical program environment initial final actual reference

private lemma controlled_reference {services : ClassicalOracleModel}
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : (Control.model services).Environment) (store : Store ctx)
    (initial final : Window.Raw capacity)
    (actual : program.applyNormalized environment.quantum
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode
          (Window.Control.prepareStep capacity physical.stream physical.width
            physical.widthBound initial)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Window.encoding capacity).encode final)))
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor
      (physical.controlledOperator program .temporary environment store)
      (1 : UnitaryOperator Reference)).applyVec (vector physical initial reference) =
      vector physical (Window.Control.restoreStep capacity physical.stream physical.width
        physical.widthBound final) reference := by
  have before := placed_reference physical
    (Window.Control.prepareProgram capacity physical.stream physical.width physical.widthBound)
    environment.quantum initial _
    ((Window.Control.prepare_realizes capacity physical.stream physical.width
      physical.widthBound environment.quantum).apply_encoded_ket initial) reference
  have middle := native_reference physical program environment.quantum _ final actual reference
  change (UnitaryOperator.prodTensor
    ((StoredPhase.nativeAt (encoding := Window.encoding capacity) (QubitLayout.canonical _)
      physical.sameWires program).matrix environment.quantum)
    (1 : UnitaryOperator Reference)).applyVec
      (vector physical (Window.Control.prepareStep capacity physical.stream physical.width
        physical.widthBound initial) reference) = vector physical final reference at middle
  have after := placed_reference physical
    (Window.Control.restoreProgram capacity physical.stream physical.width physical.widthBound)
    environment.quantum final _
    ((Window.Control.restore_realizes capacity physical.stream physical.width
      physical.widthBound environment.quantum).apply_encoded_ket final) reference
  change (UnitaryOperator.prodTensor
    (((Control.placed capacity physical.frame.window
      (Window.Control.restoreProgram capacity physical.stream physical.width
        physical.widthBound)).matrix environment.quantum *
      (StoredPhase.nativeAt (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires program).matrix environment.quantum) *
      (Control.placed capacity physical.frame.window
        (Window.Control.prepareProgram capacity physical.stream physical.width
          physical.widthBound)).matrix environment.quantum)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← Circuit.reference_product, ← Circuit.reference_product,
    UnitaryOperator.mul_applyVec, before, UnitaryOperator.mul_applyVec, middle, after]


end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
