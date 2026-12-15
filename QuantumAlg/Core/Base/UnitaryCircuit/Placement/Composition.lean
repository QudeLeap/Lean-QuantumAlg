/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Entries

/-! # Exact native physical composition on the full ambient register -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

variable {a b c : Nat} (source : QuantumLayout a) (middle : QuantumLayout b)
    (target : QuantumLayout c) (inside : Fin a ↪ Fin b) (outside : Fin b ↪ Fin c)
    (innerDim : ∀ index,
      (source.wire index).dimension = (middle.wire (inside index)).dimension)
    (outerDim : ∀ index,
      (middle.wire index).dimension = (target.wire (outside index)).dimension)

private lemma complement_eq_iff {n : Nat} (layout : QuantumLayout n) (used : Finset (Fin n))
    (row column : layout.Basis) :
    layout.restrictComplementBasis used row = layout.restrictComplementBasis used column ↔
      ∀ wire, wire ∉ used → row wire = column wire := by
  constructor
  · intro equal wire absent
    exact congrFun equal ⟨wire, Finset.mem_compl.mpr absent⟩
  · intro equal
    funext wire
    exact equal wire.val (Finset.mem_compl.mp wire.property)

local notation "ports" => Function.Embedding.trans inside outside
local notation "dimensions" => fun index => Eq.trans (innerDim index) (outerDim (inside index))

private lemma selected_compose (basis : target.Basis) :
    selectedInput source middle inside innerDim
        (selectedInput middle target outside outerDim basis) =
      selectedInput source target ports dimensions basis := by
  funext index
  apply Fin.ext
  rfl

private lemma complement_compose (row column : target.Basis) :
    target.restrictComplementBasis (Finset.univ.map ports) row =
        target.restrictComplementBasis (Finset.univ.map ports) column ↔
      (middle.restrictComplementBasis (Finset.univ.map inside)
          (selectedInput middle target outside outerDim row) =
        middle.restrictComplementBasis (Finset.univ.map inside)
          (selectedInput middle target outside outerDim column)) ∧
      (target.restrictComplementBasis (Finset.univ.map outside) row =
        target.restrictComplementBasis (Finset.univ.map outside) column) := by
  classical
  rw [complement_eq_iff, complement_eq_iff, complement_eq_iff]
  constructor
  · intro equal
    constructor
    · intro wire absent
      have remaining : outside wire ∉ Finset.univ.map ports := by
        intro present
        obtain ⟨original, _, matchWire⟩ := Finset.mem_map.mp present
        have same : inside original = wire := outside.injective matchWire
        exact absent (same ▸ Finset.mem_map_of_mem inside (Finset.mem_univ original))
      apply Fin.ext
      exact congrArg (fun value : Fin (target.wire (outside wire)).dimension => value.val)
        (equal (outside wire) remaining)
    · intro wire absent
      apply equal
      intro present
      obtain ⟨original, _, same⟩ := Finset.mem_map.mp present
      exact absent (same ▸ Finset.mem_map_of_mem outside (Finset.mem_univ (inside original)))
  · rintro ⟨insideEqual, outsideEqual⟩ wire absent
    by_cases selected : wire ∈ Finset.univ.map outside
    · obtain ⟨original, _, rfl⟩ := Finset.mem_map.mp selected
      have remaining : original ∉ Finset.univ.map inside := by
        intro present
        obtain ⟨port, _, same⟩ := Finset.mem_map.mp present
        exact absent ((congrArg outside same) ▸ Finset.mem_map_of_mem ports (Finset.mem_univ port))
      apply Fin.ext
      exact congrArg (fun value : Fin (middle.wire original).dimension => value.val)
        (insideEqual original remaining)
    · exact outsideEqual wire selected

/-- Consecutive fixed physical placements compose without changing the untouched complement. -/
lemma operatorAt_compose (operator : UnitaryOperator source.register) :
    operatorAt middle target outside outerDim (operatorAt source middle inside innerDim operator) =
      operatorAt source target ports dimensions operator := by
  classical
  apply Subtype.ext
  funext row column
  rw [operatorAt_entry middle target outside outerDim,
    operatorAt_entry source middle inside innerDim,
    operatorAt_entry source target ports dimensions, selected_compose, selected_compose]
  have same := complement_compose middle target inside outside outerDim row column
  by_cases innerEqual : middle.restrictComplementBasis (Finset.univ.map inside)
      (selectedInput middle target outside outerDim row) =
        middle.restrictComplementBasis (Finset.univ.map inside)
          (selectedInput middle target outside outerDim column)
  · by_cases outerEqual : target.restrictComplementBasis (Finset.univ.map outside) row =
        target.restrictComplementBasis (Finset.univ.map outside) column
    · simp only [innerEqual, outerEqual, same.mpr ⟨innerEqual, outerEqual⟩, ↓reduceIte, mul_one]
    · have combined : target.restrictComplementBasis (Finset.univ.map ports) row ≠
          target.restrictComplementBasis (Finset.univ.map ports) column :=
        fun equality => outerEqual (same.mp equality).2
      simp only [ite_eq_left innerEqual, ite_eq_right outerEqual, ite_eq_right combined,
        mul_one, mul_zero]
  · have combined : target.restrictComplementBasis (Finset.univ.map ports) row ≠
        target.restrictComplementBasis (Finset.univ.map ports) column :=
      fun equality => innerEqual (same.mp equality).1
    simp only [ite_eq_right innerEqual, ite_eq_right combined, mul_zero, zero_mul]

/-- Existing wire-preserving inclusion is exactly fixed-position native placement. -/
lemma operatorAt_of_embedding {m n : Nat} (small : QuantumLayout m) (large : QuantumLayout n)
    (placement : QuantumLayout.Embedding small large)
    (dim : ∀ index, (small.wire index).dimension =
      (large.wire (placement.position index)).dimension)
    (operator : UnitaryOperator small.register) :
    placement.liftOperator operator = operatorAt small large placement.position dim operator := by
  have selected (basis : large.Basis) :
      (placement.splitBasis basis).1 =
        selectedInput small large placement.position dim basis := by
    funext index
    apply Fin.ext
    exact placement.embedding_splitBasis_selected_value basis index
  apply Subtype.ext
  funext row column
  rw [QuantumLayout.Embedding.liftOperator_entry, operatorAt_entry, selected row, selected column]
  rfl

/-- The positions themselves identify the operator of an existing relabelled native inclusion. -/
lemma operatorAt_of_relabel {m n : Nat} (small : QuantumLayout m) (large : QuantumLayout n)
    (physical : Nat ↪ Nat) (placement : QuantumLayout.Embedding (small.relabel physical) large)
    (dim : ∀ index, (small.wire index).dimension =
      (large.wire (placement.position index)).dimension)
    (operator : UnitaryOperator small.register) :
    placement.liftOperator (UnitaryOperator.reindex (small.relabelBasis physical) operator) =
      operatorAt small large placement.position dim operator := by
  have selected (basis : large.Basis) :
      (small.relabelBasis physical).symm (placement.splitBasis basis).1 =
        selectedInput small large placement.position dim basis := by
    funext index
    apply Fin.ext
    exact placement.embedding_splitBasis_selected_value basis index
  apply Subtype.ext
  funext row column
  rw [QuantumLayout.Embedding.liftOperator_entry, operatorAt_entry]
  simp only [UnitaryOperator.coe_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    selected]
  rfl

end

end QuantumAlg.UnitaryCircuit
