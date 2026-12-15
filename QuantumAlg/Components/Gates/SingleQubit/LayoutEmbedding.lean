/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.SingleQubit.Support
public import QuantumAlg.Core.Base.Layout.Quantum.Embedding.Operator
import all QuantumAlg.Components.Gates.SingleQubit.Support
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Operator

/-!
# Native one-qubit operators through physical subsystem embeddings

An inclusion preserves the original wire and its dimension. Extending the
local gate by identity therefore equals the native gate at that same ambient
position, on every input and with every spectator coherence retained.
-/

namespace QuantumAlg.Gate

noncomputable section

open QuantumLayout.Embedding

variable {small large : Nat} {source : QuantumLayout small} {target : QuantumLayout large}

private lemma embedded_complement (placement : QuantumLayout.Embedding source target)
    (wire : Fin small) (row column : target.Basis) :
    ((∀ index : Fin small, index ≠ wire →
        (placement.splitBasis row).1 index = (placement.splitBasis column).1 index) ∧
      (placement.splitBasis row).2 = (placement.splitBasis column).2) ↔
      ∀ index : Fin large, index ≠ placement.position wire → row index = column index := by
  constructor
  · rintro ⟨sameLocal, sameFrame⟩ index different
    by_cases selected : index ∈ placement.selection
    · obtain ⟨localIndex, _, rfl⟩ := Finset.mem_map.mp selected
      have localDifferent : localIndex ≠ wire :=
        fun same => different (congrArg placement.position same)
      apply Fin.ext
      rw [← embedding_splitBasis_selected_value placement row localIndex,
        ← embedding_splitBasis_selected_value placement column localIndex]
      exact congrArg Fin.val (sameLocal localIndex localDifferent)
    · exact congrFun sameFrame ⟨index, Finset.mem_compl.mpr selected⟩
  · intro same
    constructor
    · intro index different
      apply Fin.ext
      rw [embedding_splitBasis_selected_value, embedding_splitBasis_selected_value]
      exact congrArg Fin.val (same (placement.position index)
        (fun equal => different (placement.position.injective equal)))
    · funext index
      exact same index.val (fun equal => (Finset.mem_compl.mp index.property)
        (equal.symm ▸ Finset.mem_map_of_mem placement.position (Finset.mem_univ wire)))

/-- Extending a native one-qubit matrix uses precisely its original ambient physical wire. -/
public lemma singleQubitAt_layoutEmbedding_matrix
    (placement : QuantumLayout.Embedding source target) (oracles : OracleModel)
    (operator : UnitaryOperator (Qubits 1)) (wire : Fin small)
    (qubit : (source.wire wire).dimension = 2) (environment : oracles.Interpretation) :
    placement.liftOperator
        ((singleQubitAt source oracles operator wire qubit).matrix environment) =
      (singleQubitAt target oracles operator (placement.position wire)
        ((congrArg QuantumWire.dimension (placement.wire_eq wire)).trans qubit)).matrix
          environment := by
  classical
  apply Subtype.ext
  funext row column
  rw [liftOperator_entry, singleQubitAt_matrix_entry_outside,
    singleQubitAt_matrix_entry_outside]
  have sourceSize : ((source.wire wire).dimension : Nat) = 2 ^ 1 :=
    (congrArg (fun size : ℕ+ => (size : Nat)) qubit).trans (by decide)
  have targetSize : ((target.wire (placement.position wire)).dimension : Nat) = 2 ^ 1 :=
    (congrArg (fun size : ℕ+ => (size : Nat))
      (congrArg QuantumWire.dimension (placement.wire_eq wire))).trans sourceSize
  change (operator
      (Fin.cast sourceSize ((placement.splitBasis row).1 wire))
      (Fin.cast sourceSize ((placement.splitBasis column).1 wire)) *
        (if ∀ index : Fin small, index ≠ wire →
          (placement.splitBasis row).1 index = (placement.splitBasis column).1 index
          then 1 else 0)) *
      (if (placement.splitBasis row).2 = (placement.splitBasis column).2 then 1 else 0) =
    operator (Fin.cast targetSize (row (placement.position wire)))
      (Fin.cast targetSize (column (placement.position wire))) *
        (if ∀ index : Fin large, index ≠ placement.position wire →
          row index = column index then 1 else 0)
  have selected (basis : target.Basis) :
      Fin.cast sourceSize ((placement.splitBasis basis).1 wire) =
        Fin.cast targetSize (basis (placement.position wire)) := by
    apply Fin.ext
    exact embedding_splitBasis_selected_value placement basis wire
  rw [selected row, selected column]
  have complement := embedded_complement placement wire row column
  by_cases sameLocal : ∀ index : Fin small, index ≠ wire →
      (placement.splitBasis row).1 index = (placement.splitBasis column).1 index
  · by_cases sameFrame : (placement.splitBasis row).2 = (placement.splitBasis column).2
    · simp only [ite_eq_left sameLocal, ite_eq_left sameFrame,
        ite_eq_left (complement.mp ⟨sameLocal, sameFrame⟩), mul_one]
    · have different := fun same => sameFrame (complement.mpr same).2
      simp only [ite_eq_left sameLocal, ite_eq_right sameFrame,
        ite_eq_right different, mul_zero]
  · have different := fun same => sameLocal (complement.mpr same).1
    simp only [ite_eq_right sameLocal, ite_eq_right different, mul_zero, zero_mul]

end

end QuantumAlg.Gate
