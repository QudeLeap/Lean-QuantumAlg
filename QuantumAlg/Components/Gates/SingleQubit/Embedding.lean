/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.SingleQubit.Support
public import QuantumAlg.Core.Execution.Context.Embedding.Selection.Values
import all QuantumAlg.Components.Gates.SingleQubit.Support
import all QuantumAlg.Core.Execution.Context.Embedding.Selection.Values
import all QuantumAlg.Core.Execution.Context.Embedding.Selection
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.Control.Operator

/-!
# Actual single-qubit matrices through a context embedding

The existing local/frame coordinates place the same native operation at the
actual caller position. Every other physical value belongs to its complete
complement, including arbitrary-dimensional systems and correlated spectators.
The equality introduces no initialization premise or new executable operation.
-/

namespace QuantumAlg.Gate

noncomputable section

variable {localCtx caller : RuntimeCtx .quantum}

private lemma embedded_local_value (placement : ContextEmbedding localCtx caller)
    (basis : caller.register.Index) (index : Fin localCtx.systemCount) :
    ((placement.basis basis).1 index).val = (basis (placement.position index)).val := by
  have value := placement.contextEmbedding_join_local_value
    (placement.basis basis).1 (placement.basis basis).2 index
  rw [Equiv.symm_apply_apply] at value
  exact value.symm

private lemma embedded_frame_value (placement : ContextEmbedding localCtx caller)
    (basis : caller.register.Index) (index : Fin placement.frame.systemCount) :
    ((placement.basis basis).2 index).val =
      (basis (placement.positions (.inr index))).val := by
  have value := placement.contextEmbedding_join_frame_value
    (placement.basis basis).1 (placement.basis basis).2 index
  rw [Equiv.symm_apply_apply] at value
  exact value.symm

private lemma embedded_single_qubit_complement
    (placement : ContextEmbedding localCtx caller) (wire : Fin localCtx.systemCount)
    (row column : caller.register.Index) :
    ((∀ index : Fin localCtx.systemCount, index ≠ wire →
        (placement.basis row).1 index = (placement.basis column).1 index) ∧
      (placement.basis row).2 = (placement.basis column).2) ↔
      ∀ index : Fin caller.systemCount, index ≠ placement.position wire →
        row index = column index := by
  constructor
  · rintro ⟨sameLocal, sameFrame⟩ index different
    obtain ⟨origin, rfl⟩ := placement.positions.surjective index
    cases origin with
    | inl localIndex =>
        have localDifferent : localIndex ≠ wire :=
          fun same => different (congrArg placement.position same)
        apply Fin.ext
        change (row (placement.position localIndex)).val =
          (column (placement.position localIndex)).val
        rw [← embedded_local_value placement row localIndex,
          ← embedded_local_value placement column localIndex]
        exact congrArg Fin.val (sameLocal localIndex localDifferent)
    | inr frameIndex =>
        apply Fin.ext
        rw [← embedded_frame_value placement row frameIndex,
          ← embedded_frame_value placement column frameIndex]
        exact congrArg Fin.val (congrFun sameFrame frameIndex)
  · intro same
    constructor
    · intro index different
      apply Fin.ext
      rw [embedded_local_value placement row index, embedded_local_value placement column index]
      exact congrArg Fin.val (same (placement.position index)
        (fun equal => different (placement.position.injective equal)))
    · funext index
      apply Fin.ext
      rw [embedded_frame_value placement row index, embedded_frame_value placement column index]
      have different : placement.positions (.inr index) ≠ placement.position wire := by
        intro equal
        have origins := placement.positions.injective equal
        cases origins
      exact congrArg Fin.val (same (placement.positions (.inr index)) different)

/-- The real context lift equals the native operation at its actual caller wire,
with identity on every other physical system and no premise on its input state. -/
public lemma singleQubitAt_contextEmbedding_matrix
    (placement : ContextEmbedding localCtx caller) (oracles : OracleModel)
    (operator : UnitaryOperator (Qubits 1)) (wire : Fin localCtx.systemCount)
    (qubit : (localCtx.quantumLayout.wire wire).dimension = 2)
    (environment : oracles.Interpretation) :
    UnitaryOperator.reindex placement.basis.symm
        (UnitaryOperator.prodTensor
          ((singleQubitAt localCtx.quantumLayout oracles operator wire qubit).matrix environment)
          (1 : UnitaryOperator placement.frame.register)) =
      (singleQubitAt caller.quantumLayout oracles operator (placement.position wire)
        ((placement.contextEmbedding_position_dimension wire).trans qubit)).matrix environment := by
  classical
  apply Subtype.ext
  funext row column
  change UnitaryOperator.prodTensor
    ((singleQubitAt localCtx.quantumLayout oracles operator wire qubit).matrix environment)
    (1 : UnitaryOperator placement.frame.register)
    (placement.basis row) (placement.basis column) = _
  rw [UnitaryOperator.unitaryOperator_prodTensor_apply]
  change ((singleQubitAt localCtx.quantumLayout oracles operator wire qubit).matrix environment)
    (placement.basis row).1 (placement.basis column).1 *
      (if (placement.basis row).2 = (placement.basis column).2 then 1 else 0) = _
  rw [singleQubitAt_matrix_entry_outside, singleQubitAt_matrix_entry_outside]
  have localSize : ((localCtx.quantumLayout.wire wire).dimension : Nat) = 2 ^ 1 :=
    (congrArg (fun size : ℕ+ => (size : Nat)) qubit).trans (by decide)
  have callerSize : ((caller.quantumLayout.wire (placement.position wire)).dimension : Nat) =
      2 ^ 1 :=
    (congrArg (fun size : ℕ+ => (size : Nat))
      (placement.contextEmbedding_position_dimension wire)).trans localSize
  change (operator
      (Fin.cast localSize ((placement.basis row).1 wire))
      (Fin.cast localSize ((placement.basis column).1 wire)) *
        (if ∀ index : Fin localCtx.systemCount, index ≠ wire →
          (placement.basis row).1 index = (placement.basis column).1 index then 1 else 0)) *
      (if (placement.basis row).2 = (placement.basis column).2 then 1 else 0) =
    operator (Fin.cast callerSize (row (placement.position wire)))
      (Fin.cast callerSize (column (placement.position wire))) *
        (if ∀ index : Fin caller.systemCount, index ≠ placement.position wire →
          row index = column index then 1 else 0)
  have selected (basis : caller.register.Index) :
      Fin.cast localSize ((placement.basis basis).1 wire) =
        Fin.cast callerSize (basis (placement.position wire)) := by
    apply Fin.ext
    exact embedded_local_value placement basis wire
  rw [selected row, selected column]
  have complement := embedded_single_qubit_complement placement wire row column
  by_cases sameLocal : ∀ index : Fin localCtx.systemCount, index ≠ wire →
      (placement.basis row).1 index = (placement.basis column).1 index
  · by_cases sameFrame : (placement.basis row).2 = (placement.basis column).2
    · simp only [ite_eq_left sameLocal, ite_eq_left sameFrame,
        ite_eq_left (complement.mp ⟨sameLocal, sameFrame⟩), mul_one]
    · have different := fun same => sameFrame (complement.mpr same).2
      simp only [ite_eq_left sameLocal, ite_eq_right sameFrame,
        ite_eq_right different, mul_zero]
  · have different := fun same => sameLocal (complement.mpr same).1
    simp only [ite_eq_right sameLocal, ite_eq_right different, mul_zero, zero_mul]

end

end QuantumAlg.Gate
