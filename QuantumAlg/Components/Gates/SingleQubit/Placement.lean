/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.SingleQubit.Support
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Entries
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-! # Exact one-qubit operators under physical subsystem placement -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

variable {small large : Nat} (source : QuantumLayout small) (target : QuantumLayout large)
    (position : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (position index)).dimension)

/-- Placing identity retains every selected and complementary physical system. -/
lemma operatorAt_one : operatorAt source target position dimensions 1 = 1 := by
  rw [operatorAt, UnitaryOperator.unitaryOperator_reindex_one,
    QuantumLayout.Embedding.embedding_liftOperator_one]

/-- Physical placement respects the actual order of operator multiplication. -/
lemma operatorAt_mul (first second : UnitaryOperator source.register) :
    operatorAt source target position dimensions (first * second) =
      operatorAt source target position dimensions first *
        operatorAt source target position dimensions second := by
  rw [operatorAt, UnitaryOperator.unitaryOperator_reindex_mul,
    QuantumLayout.Embedding.embedding_lift_mul]
  rfl

private lemma outside_placed_single (selected : Fin small) (row column : target.Basis) :
    ((∀ index : Fin small, index ≠ selected →
        selectedInput source target position dimensions row index =
          selectedInput source target position dimensions column index) ∧
      target.restrictComplementBasis (Finset.univ.map position) row =
        target.restrictComplementBasis (Finset.univ.map position) column) ↔
      ∀ index : Fin large, index ≠ position selected → row index = column index := by
  constructor
  · rintro ⟨inside, outside⟩ index different
    by_cases present : index ∈ Finset.univ.map position
    · obtain ⟨original, _, rfl⟩ := Finset.mem_map.mp present
      have originalDifferent : original ≠ selected := fun same => different (congrArg position same)
      apply Fin.ext
      have equal := congrArg (fun value : Fin (source.wire original).dimension => value.val)
        (inside original originalDifferent)
      exact equal
    · exact congrFun outside ⟨index, Finset.mem_compl.mpr present⟩
  · intro same
    constructor
    · intro index different
      apply Fin.ext
      have equal := congrArg
        (fun value : Fin (target.wire (position index)).dimension => value.val)
        (same (position index) (fun equal => different (position.injective equal)))
      exact equal
    · funext index
      exact same index.val (fun equal => (Finset.mem_compl.mp index.property)
        (equal.symm ▸ Finset.mem_map_of_mem position (Finset.mem_univ selected)))

/-- A placed one-qubit gate acts at the mapped wire and fixes the full complement. -/
lemma operatorAt_singleQubit (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (selected : Fin small) (qubit : (source.wire selected).dimension = 2)
    (environment : oracles.Interpretation) :
    operatorAt source target position dimensions
        ((Gate.singleQubitAt source oracles operator selected qubit).matrix environment) =
      (Gate.singleQubitAt target oracles operator (position selected)
        ((dimensions selected).symm.trans qubit)).matrix environment := by
  classical
  apply Subtype.ext
  ext row column
  rw [operatorAt_entry, Gate.singleQubitAt_matrix_entry_outside,
    Gate.singleQubitAt_matrix_entry_outside]
  have sourceQubit : ((source.wire selected).dimension : Nat) = 2 :=
    congrArg (fun size : ℕ+ => (size : Nat)) qubit
  have targetQubit : ((target.wire (position selected)).dimension : Nat) = 2 :=
    congrArg (fun size : ℕ+ => (size : Nat)) ((dimensions selected).symm.trans qubit)
  have selectedValue (basis : target.Basis) :
      Fin.cast sourceQubit
          (selectedInput source target position dimensions basis selected) =
        Fin.cast targetQubit (basis (position selected)) := by
    apply Fin.ext
    rfl
  let entry : Fin 2 → Fin 2 → ℂ := fun left right => operator left right
  change ((entry
      (Fin.cast sourceQubit
        (selectedInput source target position dimensions row selected))
      (Fin.cast sourceQubit
        (selectedInput source target position dimensions column selected)) *
      (if ∀ index : Fin small, index ≠ selected →
        selectedInput source target position dimensions row index =
          selectedInput source target position dimensions column index then 1 else 0)) *
      (if target.restrictComplementBasis (Finset.univ.map position) row =
        target.restrictComplementBasis (Finset.univ.map position) column then 1 else 0)) =
    entry
      (Fin.cast targetQubit (row (position selected)))
      (Fin.cast targetQubit (column (position selected))) *
      (if ∀ index : Fin large, index ≠ position selected → row index = column index
        then 1 else 0)
  rw [selectedValue row, selectedValue column]
  have outside := outside_placed_single source target position dimensions selected row column
  by_cases inside : ∀ index : Fin small, index ≠ selected →
      selectedInput source target position dimensions row index =
        selectedInput source target position dimensions column index
  · by_cases complement :
        target.restrictComplementBasis (Finset.univ.map position) row =
          target.restrictComplementBasis (Finset.univ.map position) column
    · simp only [ite_eq_left inside, ite_eq_left complement,
        ite_eq_left (outside.mp ⟨inside, complement⟩), mul_one]
    · simp only [ite_eq_left inside, ite_eq_right complement,
        ite_eq_right (fun same => complement (outside.mpr same).2), mul_zero]
  · simp only [ite_eq_right inside,
      ite_eq_right (fun same => inside (outside.mpr same).1), mul_zero, zero_mul]

/-- An actual wire-preserving embedding has the same selected-coordinate operator. -/
lemma embedding_lift_eq_operatorAt (embedding : QuantumLayout.Embedding source target)
    (operator : UnitaryOperator source.register) :
    embedding.liftOperator operator = operatorAt source target embedding.position
      (fun index => (congrArg QuantumWire.dimension (embedding.wire_eq index)).symm) operator := by
  apply Subtype.ext
  ext row column
  rw [QuantumLayout.Embedding.liftOperator_entry, operatorAt_entry]
  have selected (basis : target.Basis) : (embedding.splitBasis basis).1 =
      selectedInput source target embedding.position
        (fun index => (congrArg QuantumWire.dimension (embedding.wire_eq index)).symm) basis := by
    funext index
    apply Fin.ext
    rfl
  rw [selected row, selected column]
  rfl

end

end QuantumAlg.UnitaryCircuit
