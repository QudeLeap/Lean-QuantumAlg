/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Word
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-!
# Whole density evolution from the actual supported Hadamard columns

The support condition concerns the real input at its H boundary. It retains
all physical complements, arbitrary reference correlations, and mixed states.
This module supplies no reset or Seed preservation law.
-/

namespace QuantumAlg.QuantumFourierTransform.Semiclassical.Window

noncomputable section

open Execution EncodedBit.WindowLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width totalBits : Nat}
  {ctx : RuntimeCtx .quantum}

/-- The same zero-column equality holds for arbitrary runtime and reference basis labels. -/
lemma window_word_preparation_runtime_zero_column
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (ports : Ports ctx totalBits width)
    (sameSelected : ports.wires = placedWordWires physical same target distinct)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (row column : (ctx.register.prod Reference).Index)
    (zero : (referenceBankCoordinates ports.wires ports.qubits Reference column).1 =
      Partner.zeroBits width) :
    (UnitaryOperator.prodTensor
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical .empty target distinct)).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) row column =
      preparationOperator ports environment Reference row column := by
  rcases row with ⟨row, rowReference⟩
  rcases column with ⟨column, columnReference⟩
  obtain ⟨originalRow, rfl⟩ :=
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout same).surjective row
  obtain ⟨originalColumn, rfl⟩ :=
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout same).surjective column
  exact window_word_preparation_zero_column physical same target distinct ports sameSelected
    environment Reference originalRow originalColumn rowReference columnReference zero

/-- Real zero support gives equal full conjugation, including every reference cross term. -/
lemma window_word_preparation_density
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (ports : Ports ctx totalBits width)
    (sameSelected : ports.wires = placedWordWires physical same target distinct)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (state : DensityOperator (ctx.register.prod Reference))
    (support : ∀ basis,
      (referenceBankCoordinates ports.wires ports.qubits Reference basis).1 ≠
          Partner.zeroBits width → state.matrix basis basis = 0) :
    (UnitaryOperator.prodTensor
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical .empty target distinct)).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
        state.matrix *
      (UnitaryOperator.prodTensor
        ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
          (wordHadamardProgram physical .empty target distinct)).matrix environment)
        (1 : UnitaryOperator Reference) :
          HilbertOperator (ctx.register.prod Reference)).conjTranspose =
      preparationOperator ports environment Reference * state.matrix *
        (preparationOperator ports environment Reference).conjTranspose := by
  apply DensityOperator.conjugation_eq_on_basis_support state
    (fun basis => (referenceBankCoordinates ports.wires ports.qubits Reference basis).1 =
      Partner.zeroBits width)
  · exact support
  · intro column zero row
    exact window_word_preparation_runtime_zero_column physical same target distinct ports
      sameSelected environment Reference row column zero

end

end QuantumAlg.QuantumFourierTransform.Semiclassical.Window
