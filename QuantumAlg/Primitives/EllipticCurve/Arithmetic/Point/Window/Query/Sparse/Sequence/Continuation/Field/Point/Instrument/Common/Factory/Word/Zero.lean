/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard
import Mathlib.Tactic.FinCases

/-!
# The uniform zero column of the original parallel physical H word

Every unselected physical coordinate is retained. The selected input word
is explicitly zero; no executable reset or initialization is inferred.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

open scoped BigOperators

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

/-- A zero input word gives the exact uniform column on its full physical complement. -/
lemma wordHadamardProgram_zero_column (physical : QubitLayout encoding.width)
    (target : Word encoding width)
    (distinct : Function.Injective fun index => (target.bit index).wire)
    (environment : OracleModel.empty.Interpretation)
    (row column : physical.toQuantum.Basis)
    (zero : ∀ index, column (target.bit index).wire = 0) :
    (wordHadamardProgram physical .empty target distinct).matrix environment row column =
      if physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) row =
        physical.toQuantum.restrictComplementBasis
          (Finset.univ.map (wordPosition target distinct)) column then
        NormalizedVector.invSqrt2 ^ width else 0 := by
  have head (bit : Fin 2) : Gate.HOp bit 0 = NormalizedVector.invSqrt2 := by
    fin_cases bit <;> simp [Gate.HOp, UnitaryOperator.coe_ofMatrix]
  have uniform :
      (∏ index : Fin width, Gate.HOp (row (target.bit index).wire)
        (column (target.bit index).wire)) = NormalizedVector.invSqrt2 ^ width := by
    calc
      _ = ∏ _ : Fin width, NormalizedVector.invSqrt2 := by
        apply Finset.prod_congr rfl
        intro index _
        rw [zero index]
        exact head _
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [wordHadamardProgram_matrix_entry, uniform]
  by_cases same : physical.toQuantum.restrictComplementBasis
      (Finset.univ.map (wordPosition target distinct)) row =
      physical.toQuantum.restrictComplementBasis
        (Finset.univ.map (wordPosition target distinct)) column <;>
    simp only [same, ite_true, ite_false, mul_one, mul_zero]

end

end QuantumAlg.EncodedBit.WindowLookup
