/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Algorithms.SuperdenseCoding.Readout

/-! # The paid stored-message computation has the original decoded joint state -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma native_selected_quantumMarginal
    (environment : controlledModel.Environment) (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (supported : messageSupported count bits state) :
    ((decodeStoredMessage count).execute environment Reference state).quantumMarginal =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (physicalOperator count bits) (1 : UnitaryOperator Reference))
        state.quantumMarginal := by
  rw [decodeStoredMessage_record count environment Reference state,
    ExecutionState.mapClassical_quantumMarginal]
  have selected :
      state.applyUnitary (fun entry => UnitaryOperator.prodTensor (prescribed count entry.1)
        (1 : UnitaryOperator Reference)) =
      state.applyUnitary (fun _ => UnitaryOperator.prodTensor (physicalOperator count bits)
        (1 : UnitaryOperator Reference)) := by
    apply ExecutionState.ext
    intro entry
    by_cases absent : (state.block entry).mass = 0
    · apply DensityOperator.ext
      rw [ExecutionState.applyUnitary_block, ExecutionState.applyUnitary_block,
        DensityOperator.eq_zero_of_mass_eq_zero _ absent]
      simp only [DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [ExecutionState.applyUnitary_block, ExecutionState.applyUnitary_block,
        prescribed, supported entry absent, storedBits_messageValue]
  have same := congrArg (fun current => current.quantumMarginal) selected
  exact same.trans (ExecutionState.fixedUnitary_quantumMarginal state
    (UnitaryOperator.prodTensor (physicalOperator count bits) (1 : UnitaryOperator Reference)))

private lemma native_selected_localState
    (environment : controlledModel.Environment) (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (supported : messageSupported count bits state)
    (initial : state.quantumMarginal.marginalLeft = DensityOperator.ofPure (initialState count)) :
    ((decodeStoredMessage count).execute environment Reference state).quantumMarginal.marginalLeft =
      DensityOperator.ofPure (NormalizedVector.ket (finalBasis count bits)) := by
  rw [native_selected_quantumMarginal environment count bits state supported,
    DensityOperator.localUnitary_marginalLeft, initial, ← DensityOperator.ofPure_apply]
  congr 1
  apply NormalizedVector.ext
  intro basis
  exact congrArg (fun vector : HilbertVector (context count).register => vector basis)
    (superdense_physical_correct count bits)

end

end QuantumAlg.SuperdenseCoding.Execution
