/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Matrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer.Placement
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Operator.Commutation
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # The same ambient X product for either group layout order -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {count : Nat} {layout : QuantumLayout count} {oracles : OracleModel}

private def XAtQubit (environment : oracles.Interpretation) (position : Fin count) :
    UnitaryOperator layout.register :=
  if qubit : (layout.wire position).dimension = 2 then
    (Gate.singleQubitAt layout oracles Gate.XOp position qubit).matrix environment
  else 1

private lemma local_x_selection (position : Fin count)
    (qubit : (layout.wire position).dimension = 2) :
    (Gate.singleQubitApplication layout Gate.XOp position qubit).embedding.selection =
      {position} := by
  ext other
  rw [QuantumLayout.Embedding.selection, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
  change (∃ _ : Fin 1, position = other) ↔ other = position
  simp only [exists_const, eq_comm]

private lemma XAtQubit_commute (environment : oracles.Interpretation)
    {first second : Fin count} (different : first ≠ second) :
    Commute (XAtQubit (layout := layout) environment first)
      (XAtQubit (layout := layout) environment second) := by
  unfold XAtQubit
  by_cases firstQubit : (layout.wire first).dimension = 2
  · by_cases secondQubit : (layout.wire second).dimension = 2
    · rw [dite_eq_left firstQubit, dite_eq_left secondQubit]
      let left := Gate.singleQubitApplication layout Gate.XOp first firstQubit
      let right := Gate.singleQubitApplication layout Gate.XOp second secondQubit
      have separate : Disjoint left.embedding.selection right.embedding.selection := by
        change Disjoint
          (Gate.singleQubitApplication layout Gate.XOp first firstQubit).embedding.selection
          (Gate.singleQubitApplication layout Gate.XOp second secondQubit).embedding.selection
        rw [local_x_selection, local_x_selection]
        exact Finset.disjoint_singleton.mpr different
      change Commute (left.embedding.liftOperator left.occurrence.operator)
        (right.embedding.liftOperator right.occurrence.operator)
      exact QuantumLayout.Embedding.liftOperator_commute_of_disjoint
        left.embedding right.embedding separate _ _
    · rw [dite_eq_right secondQubit]
      exact Commute.one_right _
  · rw [dite_eq_right firstQubit]
    exact Commute.one_left _

/-- Permuting distinct physical qubit destinations keeps the entire ambient X operator. -/
private lemma XAtQubit_prod_perm (environment : oracles.Interpretation)
    {placed expected : List (Fin count)} (distinct : placed.Nodup)
    (order : placed.Perm expected) :
    (placed.map (XAtQubit (layout := layout) environment)).reverse.prod =
      (expected.map (XAtQubit (layout := layout) environment)).reverse.prod := by
  simp only [← List.map_reverse]
  have reordered := (placed.reverse_perm.trans order).trans expected.reverse_perm.symm
  exact (reordered.map _).prod_eq' (List.pairwise_map.mpr
    ((List.nodup_reverse.mpr distinct).imp
      (fun different => XAtQubit_commute environment different)))

end

end QuantumAlg.EncodedBit.WindowLookup
