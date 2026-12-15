/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Size
public import QuantumAlg.Primitives.Trotter.PauliRotation.Construction
public import QuantumAlg.Core.Base.UnitaryCircuit.Size.Binary
import all QuantumAlg.Primitives.Trotter.PauliRotation.Construction
import all QuantumAlg.Primitives.Trotter.PauliRotation.Basis
import all QuantumAlg.Primitives.Trotter.PauliRotation.Parity
import all QuantumAlg.Primitives.Trotter.PauliRotation.Rotation
import all QuantumAlg.Primitives.Trotter.PauliRotation.Tensor
import all QuantumAlg.Primitives.Trotter.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Binary
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint

/-!
# Structural size of native Pauli rotations

The bound counts every parallel, sequential and repetition node, including idle
wires. Only the concrete parity fan-in is inverted in the counting argument.
-/

namespace QuantumAlg.Trotter
noncomputable section

open PauliRotation

private lemma tensor_size_le {n : Nat} (words : Fin n → NativeCircuit 1) (bound : Nat)
    (bounded : ∀ index, (words index).size ≤ bound) :
    (tensorCircuit words).size ≤ (bound + 1) * n + 1 := by
  induction n with
  | zero =>
      change 1 ≤ 1
      exact Nat.le_refl _
  | succ n ih =>
      rw [tensorCircuit, UnitaryCircuit.castQubitWidth_size,
        UnitaryCircuit.parallelBinary, UnitaryCircuit.unitaryCircuit_parallel_size,
        UnitaryCircuit.unitaryCircuit_relabel_size, Nat.mul_succ]
      have first := bounded 0
      have rest := ih (fun index => words index.succ) (fun index => bounded index.succ)
      calc
        1 + (words 0).size + (tensorCircuit (fun index : Fin n => words index.succ)).size
            ≤ 1 + bound + ((bound + 1) * n + 1) :=
          Nat.add_le_add (Nat.add_le_add_left first 1) rest
        _ = _ := by omega

private lemma input_size_le {n : Nat} (P : PauliString n) :
    (inputLayer P).size ≤ 5 * n + 1 := by
  apply tensor_size_le _ 4
  intro index
  cases P index <;> decide

private lemma output_size_le {n : Nat} (P : PauliString n) :
    (outputLayer P).size ≤ 4 * n + 1 := by
  apply tensor_size_le _ 3
  intro index
  cases P index <;> decide

private lemma rotation_size_le {n : Nat} (target : Fin n) (angle : ℝ) :
    (rotationAt target angle).size ≤ 2 * n + 1 := by
  apply tensor_size_le _ 1
  intro index
  split <;> rfl

private lemma parity_size {n : Nat} (target : Fin n) (controls : List (Control target)) :
    (parity target controls).size = 2 * controls.length + 1 := by
  induction controls with
  | nil => rfl
  | cons first rest ih =>
      change 1 + 1 + (parity target rest).size = 2 * (rest.length + 1) + 1
      rw [ih]
      omega

private lemma parity_inverse_size {n : Nat} (target : Fin n)
    (controls : List (Control target)) :
    (parity target controls).inverse.size = 2 * controls.length + 1 := by
  induction controls with
  | nil => rfl
  | cons first rest ih =>
      change 1 + (parity target rest).inverse.size + 1 = 2 * (rest.length + 1) + 1
      rw [ih]
      omega

private lemma central_size_le {n : Nat} (P : PauliString n) (target : Fin n) (angle : ℝ) :
    (central P target angle).size ≤ 4 * (controls P target).length + 2 * n + 5 := by
  rw [central, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_seq_size, parity_size, parity_inverse_size]
  have rotation := rotation_size_le target angle
  omega

/-- A width-only bound for the full stored Pauli word, including idle tensor factors. -/
public lemma expPauli_size_le {n : Nat} [NeZero n] (P : PauliString n) (angle : ℝ) :
    (expPauli P angle).size ≤ 15 * n + 9 := by
  by_cases active : P.support.Nonempty
  · rw [expPauli, dite_eq_left active, UnitaryCircuit.unitaryCircuit_seq_size,
      UnitaryCircuit.unitaryCircuit_seq_size]
    have input := input_size_le P
    have output := output_size_le P
    have middle := central_size_le P (P.support.max' active) angle
    have count : (controls P (P.support.max' active)).length ≤ n := by
      rw [controls_length P _ (Finset.max'_mem _ _)]
      have cardinal : P.support.card ≤ n := by
        simpa only [Fintype.card_fin] using (Finset.card_le_univ P.support)
      change P.support.card - 1 ≤ n
      omega
    omega
  · rw [expPauli, dite_eq_right active]
    change 1 ≤ 15 * n + 9
    omega

end
namespace PauliRotation

/-- A width-only allowance for the owned Pauli rotation program. -/
public def codeSizeLimit (width : Nat) : Nat := 15 * width + 11

/-- The exact endpoint word fits the bound at arbitrary angle and support. -/
public lemma algorithm_codeSize_le {n : Nat} [NeZero n] (P : PauliString n) (angle : ℝ) :
    (UnitaryExecution.Owned.algorithm (expPauli P angle)).run.code.size ≤ codeSizeLimit n := by
  rw [UnitaryExecution.Owned.algorithm_codeSize]
  have body := expPauli_size_le P angle
  unfold codeSizeLimit
  omega

end PauliRotation

end QuantumAlg.Trotter
