/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Physical
import all QuantumAlg.Components.Gates.Hadamard.Layer
import all QuantumAlg.Components.Gates.SingleQubit.Product
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor.Matrix
import all QuantumAlg.Core.Base.WireAddress

/-! # The original parallel Hadamards have the pure little-endian physical mask matrix -/

namespace QuantumAlg.Gate.HadamardLayer

noncomputable section

open scoped BigOperators

private lemma tensor_matrix_right_first {gates : GateModel} {oracles : OracleModel}
    {m n : Nat} {left : QuantumLayout m} {right : QuantumLayout n}
    (first : UnitaryCircuit gates oracles left) (second : UnitaryCircuit gates oracles right)
    (disjoint : List.Disjoint left.identities right.identities)
    (environment : oracles.Interpretation) :
    ((first.tensor second disjoint).matrix environment) =
      (QuantumLayout.appendLeftEmbedding left right disjoint).liftOperator
        (first.matrix environment) *
      (QuantumLayout.appendRightEmbedding left right disjoint).liftOperator
        (second.matrix environment) := by
  classical
  apply Subtype.ext
  funext row column
  rw [UnitaryCircuit.tensor_native_matrix_entry]
  symm
  change (∑ index : (QuantumLayout.append left right disjoint).Basis,
    (QuantumLayout.appendLeftEmbedding left right disjoint).liftOperator
      (first.matrix environment) row index *
    (QuantumLayout.appendRightEmbedding left right disjoint).liftOperator
      (second.matrix environment) index column) = _
  rw [← Equiv.sum_comp (QuantumLayout.appendBasisEquiv left right disjoint).symm]
  simp only [QuantumLayout.appendLeftEmbedding_lift_entry,
    QuantumLayout.appendRightEmbedding_lift_entry, Equiv.apply_symm_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  let rowPair := QuantumLayout.appendBasisEquiv left right disjoint row
  let columnPair := QuantumLayout.appendBasisEquiv left right disjoint column
  have each (index : left.Basis) :
      (∑ j : right.Basis, if index = columnPair.1 then
        if rowPair.2 = j then (first.matrix environment) rowPair.1 index *
          (second.matrix environment) j columnPair.2 else 0 else 0) =
        if index = columnPair.1 then (first.matrix environment) rowPair.1 index *
          (second.matrix environment) rowPair.2 columnPair.2 else 0 := by
    by_cases same : index = columnPair.1
    · simp only [same, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [same, ↓reduceIte, Finset.sum_const_zero]
  change (∑ i : left.Basis, ∑ j : right.Basis, if i = columnPair.1 then
    if rowPair.2 = j then (first.matrix environment) rowPair.1 i *
      (second.matrix environment) j columnPair.2 else 0 else 0) = _
  simp_rw [each]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private lemma castLayout_matrix_maskedProduct {oracles : OracleModel} {width : Nat}
    {before after : QuantumLayout width} (same : before = after)
    (body : UnitaryCircuit AlgorithmGate.model oracles before)
    (environment : oracles.Interpretation)
    (qubits : ∀ index, (before.wire (WireAddress.littleEndianWire index)).dimension = 2)
    (afterQubits : ∀ index, (after.wire (WireAddress.littleEndianWire index)).dimension = 2)
    (actual : body.matrix environment =
      Gate.maskedProduct before oracles Gate.HOp WireAddress.littleEndianWire qubits
        (fun _ => true) environment) :
    (body.castLayout same).matrix environment =
      Gate.maskedProduct after oracles Gate.HOp WireAddress.littleEndianWire afterQubits
        (fun _ => true) environment := by
  subst after
  exact actual

/-- The original full native layer equals its exact little-endian physical mask. -/
lemma circuit_eq_littleEndianProduct (oracles : OracleModel) (width : Nat)
    (environment : oracles.Interpretation) :
    (circuit oracles width).matrix environment =
      Gate.maskedProduct (layout width) oracles Gate.HOp WireAddress.littleEndianWire
        (fun _ => rfl) (fun _ => true) environment := by
  induction width with
  | zero => rfl
  | succ width ih =>
    let endGate := Gate.singleQubitAt (lastLayout width) oracles Gate.HOp 0
      (hadamardLayer_last_dimension width)
    let separate := hadamardLayer_layout_disjoint width
    let left := QuantumLayout.appendLeftEmbedding (layout width) (lastLayout width) separate
    let right := QuantumLayout.appendRightEmbedding (layout width) (lastLayout width) separate
    let combined := QuantumLayout.append (layout width) (lastLayout width) separate
    let bitQubit (bit : Fin (width + 1)) :
        (combined.wire (WireAddress.littleEndianWire bit)).dimension = 2 := by
      unfold combined
      rw [hadamardLayer_layout_append width]
      rfl
    have endPosition : right.position 0 = WireAddress.littleEndianWire (0 : Fin (width + 1)) := by
      apply Fin.ext
      change width + 0 = width + 1 - 1 - 0
      omega
    have lowerPositions (index : Fin width) :
        left.position (WireAddress.littleEndianWire index) =
          WireAddress.littleEndianWire index.succ := by
      apply Fin.ext
      change width - 1 - index.val = width + 1 - 1 - (index.val + 1)
      omega
    have endMatrix :
        right.liftOperator (endGate.matrix environment) =
          (Gate.singleQubitAt combined oracles Gate.HOp
            (WireAddress.littleEndianWire (0 : Fin (width + 1))) (bitQubit 0)).matrix environment
        := by
      have dimensions (index : Fin 1) : ((lastLayout width).wire index).dimension =
          (combined.wire (right.position index)).dimension :=
        congrArg QuantumWire.dimension (right.wire_eq index).symm
      rw [UnitaryCircuit.operatorAt_of_embedding _ _ right dimensions]
      unfold endGate
      rw [UnitaryCircuit.operatorAt_singleQubit]
      exact FiniteCyclicDLP.OrderPreparation.Runtime.singleQubitAt_samePort
        combined environment Gate.HOp endPosition _ _
    have beginning :
        left.liftOperator ((circuit oracles width).matrix environment) =
          Gate.maskedProduct combined oracles Gate.HOp
            (fun index : Fin width => WireAddress.littleEndianWire index.succ)
            (fun index => bitQubit index.succ) (fun _ => true) environment := by
      rw [ih, Gate.maskedProduct_embedding]
      exact Gate.maskedProduct_congr combined oracles Gate.HOp
        (fun index => left.position (WireAddress.littleEndianWire index))
        (fun index : Fin width => WireAddress.littleEndianWire index.succ) _ _
        lowerPositions (fun _ => true) environment
    change (((circuit oracles width).tensor endGate separate).castLayout
      (hadamardLayer_layout_append width)).matrix environment = _
    apply castLayout_matrix_maskedProduct _ _ _ bitQubit
    rw [tensor_matrix_right_first, endMatrix, beginning]
    unfold Gate.maskedProduct
    simp only [List.ofFn_succ, List.foldr_cons, ↓reduceIte]

end

end QuantumAlg.Gate.HadamardLayer
