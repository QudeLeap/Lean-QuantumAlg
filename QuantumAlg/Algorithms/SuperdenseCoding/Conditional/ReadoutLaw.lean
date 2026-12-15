/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Observed
import all QuantumAlg.Algorithms.SuperdenseCoding.Readout
import all QuantumAlg.Core.Execution.State.Pure
import all QuantumAlg.Core.Execution.Measurement.Matrix
import all QuantumAlg.Core.Execution.Measured.FeedForward
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-! # The unchanged real readouts of the decoded joint state -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution
open scoped ComplexOrder

attribute [local instance] Classical.decEq Classical.propDecidable

private lemma supported_row_zero {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (seed : ctx.register.Index)
    (pure : state.quantumMarginal.marginalLeft =
      DensityOperator.ofPure (NormalizedVector.ket seed))
    (entry : Store ctx × History) (left right : ctx.register.Index)
    (leftRef rightRef : Reference.Index) (different : left ≠ seed) :
    (state.block entry).matrix (left, leftRef) (right, rightRef) = 0 := by
  have promise : (StatePromise.pure (NormalizedVector.ket seed)).Holds
      state.quantumMarginal.marginalLeft := by
    rw [pure]
    change (DensityOperator.ofPure _).matrix = (DensityOperator.ofPure _).mass • _
    rw [DensityOperator.ofPure_normalized]
    simp only [one_smul]
  have block := ExecutionState.block_pureKet_of_localMarginal state seed promise entry
  have diagonal : (state.block entry).marginalLeft.matrix left left = 0 := by
    change (state.block entry).marginalLeft.matrix =
      (state.block entry).marginalLeft.mass •
        (DensityOperator.ofPure (NormalizedVector.ket seed)).matrix at block
    rw [block, Matrix.smul_apply, DensityOperator.ofPure_matrix]
    simp only [NormalizedVector.ket_apply, ite_eq_right different, zero_mul, smul_zero]
  exact DensityOperator.joint_row_zero_of_marginal_diagonal_zero
    (state.block entry) left diagonal leftRef (right, rightRef)

private lemma supported_column_zero {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (seed : ctx.register.Index)
    (pure : state.quantumMarginal.marginalLeft =
      DensityOperator.ofPure (NormalizedVector.ket seed))
    (entry : Store ctx × History) (left right : ctx.register.Index)
    (leftRef rightRef : Reference.Index) (different : right ≠ seed) :
    (state.block entry).matrix (left, leftRef) (right, rightRef) = 0 := by
  rw [← (state.block entry).positive.isHermitian.apply (left, leftRef) (right, rightRef),
    supported_row_zero state seed pure entry right left rightRef leftRef different, star_zero]

private lemma labels_self {ctx : RuntimeCtx .quantum}
    (readouts : List (ZReadout ctx)) (basis : ctx.register.Index) :
    Circuit.measurementLabelsAgree readouts basis basis := by
  induction readouts with
  | nil => trivial
  | cons head tail ih => exact ⟨rfl, ih⟩

/-- Deterministic basis readout keeps the complete original local-reference matrix. -/
lemma native_measurement_quantumMarginal
    (environment : controlledModel.Environment) (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (pure : state.quantumMarginal.marginalLeft =
      DensityOperator.ofPure (NormalizedVector.ket (finalBasis count bits))) :
    (((Circuit.measurementSequence (allowAllocation := false) (gates := AlgorithmGate.model)
      (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
        (readouts count)).execute environment) Reference state).quantumMarginal =
        state.quantumMarginal := by
  apply DensityOperator.ext
  ext ⟨left, leftRef⟩ ⟨right, rightRef⟩
  have measured := Circuit.measurementSequence_weightedMatrixEntry
    (allowAllocation := false) (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := .empty)
    (readouts count) environment state (fun _ => (1 : ℂ)) left right leftRef rightRef
  have entryEquation :
      (((Circuit.measurementSequence (allowAllocation := false) (gates := AlgorithmGate.model)
        (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
        (readouts count)).execute environment) Reference state).quantumMarginal.matrix
          (left, leftRef) (right, rightRef) =
        if Circuit.measurementLabelsAgree (readouts count) left right then
          state.quantumMarginal.matrix (left, leftRef) (right, rightRef) else 0 := by
    simpa only [ExecutionState.weightedMatrixEntry, one_mul,
      ExecutionState.quantumMarginal, Matrix.sum_apply] using measured
  rw [entryEquation]
  by_cases same : Circuit.measurementLabelsAgree (readouts count) left right
  · rw [ite_eq_left same]
  · rw [ite_eq_right same]
    symm
    change (∑ entry, (state.block entry).matrix) (left, leftRef) (right, rightRef) = 0
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro entry _
    by_cases leftSeed : left = finalBasis count bits
    · have rightDifferent : right ≠ finalBasis count bits := by
        intro rightSeed
        exact same (leftSeed ▸ rightSeed ▸ labels_self (readouts count) (finalBasis count bits))
      exact supported_column_zero state _ pure entry left right leftRef rightRef rightDifferent
    · exact supported_row_zero state _ pure entry left right leftRef rightRef leftSeed

/-- Every actual result write contains the corresponding bit of the decoded joint state. -/
private lemma native_written_result_cell (count : Nat) (bits : SuperdenseMessage count)
    (store : Store (context count)) (block : Fin count) (side : Fin 2) :
    (Circuit.writeMeasurementPath (allowAllocation := false) (gates := AlgorithmGate.model)
      (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
      (readouts count) store
      (Circuit.measurementBasisPath (allowAllocation := false) (gates := AlgorithmGate.model)
        (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
        (readouts count) (finalBasis count bits))).read
          (.storage (resultCell count (wireIndex block side)).toCStorageRef) =
      .finite (binaryBit (if side.val = 0 then (bits block).2 else (bits block).1)) := by
  apply finite_value_eq
  exact (QubitReadouts.written_value (allowAllocation := false)
    (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (services := .empty)
    (position count) (position_dimension count) (resultCell count)
    (MeasurementCells.reference_key_injective (inputContext count) 2 (width count))
    store (finalBasis count bits) (wireIndex block side)).trans
      (finalBasis_coordinate count bits block side)

/-- Reading the actual stored outcomes yields the entire original message. -/
private lemma native_written_output (count : Nat) (bits : SuperdenseMessage count)
    (store : Store (context count)) :
    (Circuit.writeMeasurementPath (allowAllocation := false) (gates := AlgorithmGate.model)
      (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
      (readouts count) store
      (Circuit.measurementBasisPath (allowAllocation := false) (gates := AlgorithmGate.model)
        (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
        (readouts count) (finalBasis count bits))).read (resultInput count) =
      messageValue bits := by
  change CShape.Value.fixedVector _ = CShape.Value.fixedVector _
  apply congrArg CShape.Value.fixedVector
  funext block
  change CShape.Value.product _ _ = CShape.Value.product _ _
  rw [native_written_result_cell, native_written_result_cell]
  rfl


/-- Incorrect outputs have zero complete quantum-reference block after the actual writes. -/
lemma native_measurement_wrong_output_zero (environment : controlledModel.Environment)
    (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (pure : state.quantumMarginal.marginalLeft =
      DensityOperator.ofPure (NormalizedVector.ket (finalBasis count bits))) :
    (ExecutionState.filterClassical
      (((Circuit.measurementSequence (allowAllocation := false) (gates := AlgorithmGate.model)
        (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
        (readouts count)).execute environment) Reference state)
      (fun entry => entry.1.read (resultInput count) ≠ messageValue bits)).quantumMarginal =
        DensityOperator.zero _ := by
  apply DensityOperator.ext
  ext ⟨left, leftRef⟩ ⟨right, rightRef⟩
  rw [ExecutionState.filterClassical_matrix_weighted,
    Circuit.measurementSequence_weightedMatrixEntry, DensityOperator.zero_matrix, Matrix.zero_apply]
  split
  · unfold ExecutionState.weightedMatrixEntry
    apply Finset.sum_eq_zero
    intro entry _
    by_cases same : left = finalBasis count bits
    · subst left
      change (if (Circuit.writeMeasurementPath (readouts count) entry.1
        (Circuit.measurementBasisPath (readouts count) (finalBasis count bits))).read
          (resultInput count) ≠ messageValue bits then (1 : ℂ) else 0) * _ = 0
      have written := native_written_output count bits entry.1
      have good : ¬(Circuit.writeMeasurementPath (allowAllocation := false)
          (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
          (classicalOracles := .empty) (readouts count) entry.1
          (Circuit.measurementBasisPath (allowAllocation := false) (gates := AlgorithmGate.model)
            (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
            (readouts count) (finalBasis count bits))).read (resultInput count) ≠
              messageValue bits := fun wrong => wrong written
      let entryMatrix : ℂ := (state.block entry).matrix
        (finalBasis count bits, leftRef) (right, rightRef)
      exact (congrArg (fun weight : ℂ => weight * entryMatrix) (ite_eq_right good)).trans
        (zero_mul entryMatrix)
    · rw [supported_row_zero state _ pure entry left right leftRef rightRef same, mul_zero]
  · rfl

/-- Both actual stored selections, decoding and measured outputs realize the original channel. -/
private lemma native_complete_channel
    (environment : controlledModel.Environment) (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (supported : messageSupported count bits state)
    (initial : state.quantumMarginal.marginalLeft = DensityOperator.ofPure (initialState count)) :
    ((nativeCode count).execute environment Reference state).quantumMarginal =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (physicalOperator count bits) (1 : UnitaryOperator Reference))
        state.quantumMarginal := by
  rw [nativeCode, Circuit.execute_seq, State.mapHistory_quantumMarginal]
  change ((Circuit.measurementSequence (allowAllocation := false)
    (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := .empty)
      (readouts count)).execute environment Reference
        ((decodeStoredMessage count).execute environment Reference state)).quantumMarginal = _
  rw [native_measurement_quantumMarginal environment count bits _
      (native_selected_localState environment count bits state supported initial),
    native_selected_quantumMarginal environment count bits state supported]

end

end QuantumAlg.SuperdenseCoding.Execution
