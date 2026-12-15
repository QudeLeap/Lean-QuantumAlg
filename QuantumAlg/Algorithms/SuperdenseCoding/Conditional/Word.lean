/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Matrix
import all QuantumAlg.Components.Gates.SingleQubit.Product
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition

/-! # Regroup the original two-qubit words into physical Pauli layers and a decoder -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate UnitaryCircuit

private def pauliWord (gate : UnitaryOperator (Qubits 1)) :
    (count : Nat) → (Fin count → Bool) →
      UnitaryCircuit AlgorithmGate.model .empty (layout count)
  | 0, _ => .identity AlgorithmGate.model .empty (layout 0)
  | count + 1, mask =>
      (pauliWord gate count (fun index => mask index.castSucc)).parallelBinary
        (selectedGate (mask (Fin.last count)) gate)

private def decoderWord : (count : Nat) → UnitaryCircuit AlgorithmGate.model .empty (layout count)
  | 0 => .identity AlgorithmGate.model .empty (layout 0)
  | count + 1 => (decoderWord count).parallelBinary decodingWord

private lemma reverseProduct_append {R : Register} (operators : List (UnitaryOperator R))
    (last : UnitaryOperator R) :
    (operators ++ [last]).foldr (fun operator accumulated => accumulated * operator) 1 =
      last * operators.foldr (fun operator accumulated => accumulated * operator) 1 := by
  induction operators with
  | nil => simp only [List.nil_append, List.foldr_cons, List.foldr_nil, one_mul, mul_one]
  | cons first tail prior => simp only [List.cons_append, List.foldr_cons, prior, mul_assoc]

private lemma alice_index_value {count : Nat} (index : Fin count) :
    (wireIndex index 0).val = index.val * 2 := by
  change 0 + 2 * index.val = index.val * 2
  rw [Nat.zero_add, Nat.mul_comm]

private lemma prefix_alice_index {count : Nat} (index : Fin count) :
    (binaryPrefixEmbedding (width count) 2).position (wireIndex index 0) =
      wireIndex index.castSucc 0 := by
  apply Fin.ext
  exact (alice_index_value index).trans (alice_index_value index.castSucc).symm

private lemma suffix_alice_index (count : Nat) :
    (binarySuffixEmbedding (width count) 2).position (0 : Fin 2)
      = wireIndex (Fin.last count) 0 := by
  apply Fin.ext
  change width count + 0 = (wireIndex (Fin.last count) 0).val
  rw [alice_index_value, width_eq]
  rfl

private lemma singleQubitAt_eq_of_index {count : Nat} (physical : QuantumLayout count)
    (operator : UnitaryOperator (Qubits 1))
    (first second : Fin count) (same : first = second)
    (firstQubit : (physical.wire first).dimension = 2)
    (secondQubit : (physical.wire second).dimension = 2) :
    Gate.singleQubitAt physical .empty operator first firstQubit =
      Gate.singleQubitAt physical .empty operator second secondQubit := by
  subst second
  rfl

/-- The parallel layer gives exactly the ordered product on Alice's original wire indices. -/
private lemma pauliWord_matrix (gate : UnitaryOperator (Qubits 1))
    (environment : OracleModel.empty.Interpretation) :
    ∀ (count : Nat) (mask : Fin count → Bool),
      (pauliWord gate count mask).matrix environment =
        Gate.maskedProduct (layout count) .empty gate (fun index => wireIndex index 0)
          (fun _ => rfl) mask environment := by
  intro count
  induction count with
  | zero =>
      intro mask
      simp only [pauliWord, UnitaryCircuit.identity_matrix, Gate.maskedProduct, List.ofFn_zero,
        List.foldr_nil]
  | succ count prior =>
      intro mask
      let first := pauliWord gate count (fun index => mask index.castSucc)
      let last := selectedGate (mask (Fin.last count)) gate
      let left := binaryPrefixEmbedding (width count) 2
      let right := binarySuffixEmbedding (width count) 2
      have firstMatrix :
          left.liftOperator (first.matrix environment) =
          Gate.maskedProduct (layout (count + 1)) .empty gate
            (fun index : Fin count => wireIndex index.castSucc 0) (fun _ => rfl)
            (fun index => mask index.castSucc) environment := by
        rw [show first.matrix environment = _ from prior (fun index => mask index.castSucc),
          Gate.maskedProduct_embedding]
        exact Gate.maskedProduct_congr (layout (count + 1)) .empty gate _ _ _ _
          prefix_alice_index _ _
      have lastMatrix :
          right.liftOperator ((last.relabel (binarySuffixShift (width count))).matrix environment) =
            if mask (Fin.last count) then
              (Gate.singleQubitAt (layout (count + 1)) .empty gate
                (wireIndex (Fin.last count) 0) rfl).matrix environment else 1 := by
        have placed :
            right.liftOperator ((last.relabel (binarySuffixShift (width count))).matrix
              environment) =
            operatorAt blockLayout (layout (count + 1)) right.position (fun _ => rfl)
              (last.matrix environment) := by
          rw [relabel_matrix]
          exact operatorAt_of_relabel _ _ _ _ _ _
        rw [placed]
        cases selected : mask (Fin.last count) with
        | false =>
            simp only [last, selected, selectedGate, Bool.false_eq_true, ite_false,
              UnitaryCircuit.identity_matrix]
            exact operatorAt_one _ _ _ _
        | true =>
            simp only [last, selected, selectedGate, ↓reduceIte]
            have placedGate := operatorAt_singleQubit blockLayout
              (layout (count + 1)) right.position (fun _ => rfl)
              .empty gate (0 : Fin 2) rfl environment
            exact placedGate.trans (congrArg (fun program => program.matrix environment)
              (singleQubitAt_eq_of_index (layout (count + 1)) gate _ _
                (suffix_alice_index count) _ _))
      change ((first.parallelBinary last).matrix environment) = _
      rw [parallelBinary, parallel_matrix_raw, lastMatrix, firstMatrix]
      unfold Gate.maskedProduct
      rw [List.ofFn_succ_last, reverseProduct_append]
      rfl

private abbrev layeredWord (count : Nat) (bits : SuperdenseMessage count) :=
  ((pauliWord XOp count (fun index => (bits index).1)).seq
    (pauliWord ZOp count (fun index => (bits index).2))).seq (decoderWord count)

private lemma regroup_matrix {priorWidth : Nat}
    (firstX firstZ firstDecode : UnitaryCircuit AlgorithmGate.model .empty
      (QuantumSignature.qubits priorWidth).canonicalPlacement.layout)
    (lastX lastZ lastDecode : UnitaryCircuit AlgorithmGate.model .empty blockLayout)
    (environment : OracleModel.empty.Interpretation) :
    (firstDecode.parallelBinary lastDecode).binaryMatrix environment *
        ((firstZ.parallelBinary lastZ).binaryMatrix environment *
          (firstX.parallelBinary lastX).binaryMatrix environment) =
      (((firstX.seq firstZ).seq firstDecode).parallelBinary
        ((lastX.seq lastZ).seq lastDecode)).binaryMatrix environment := by
  rw [parallelBinary_binaryMatrix, parallelBinary_binaryMatrix, parallelBinary_binaryMatrix,
    parallelBinary_binaryMatrix]
  simp only [unitaryCircuit_binaryMatrix_seq]
  apply Subtype.ext
  change HilbertOperator.tensor _ _ * (HilbertOperator.tensor _ _ *
    HilbertOperator.tensor _ _) = _
  rw [HilbertOperator.tensor_mul_tensor, HilbertOperator.tensor_mul_tensor]
  rfl

/-- The regrouped native layers retain the exact source operator on all supplied pairs. -/
private lemma layeredWord_binaryMatrix
    (environment : OracleModel.empty.Interpretation) (count : Nat) :
    ∀ bits : SuperdenseMessage count,
      (layeredWord count bits).binaryMatrix environment =
        (word count bits).binaryMatrix environment := by
  induction count with
  | zero =>
      intro bits
      simp only [layeredWord, pauliWord, decoderWord, word,
        unitaryCircuit_binaryMatrix_seq, unitaryCircuit_binaryMatrix_identity, one_mul]
  | succ count prior =>
      intro bits
      let firstX := pauliWord XOp count (fun index => (bits index.castSucc).1)
      let firstZ := pauliWord ZOp count (fun index => (bits index.castSucc).2)
      let firstDecode := decoderWord count
      let lastX := selectedGate (bits (Fin.last count)).1 XOp
      let lastZ := selectedGate (bits (Fin.last count)).2 ZOp
      let firstWord := (firstX.seq firstZ).seq firstDecode
      let lastWord := (lastX.seq lastZ).seq decodingWord
      let recorded := word count (fun index => bits index.castSucc)
      have earlier : firstWord.binaryMatrix environment = recorded.binaryMatrix environment :=
        prior (fun index => bits index.castSucc)
      have combine :
          (firstWord.parallelBinary lastWord).binaryMatrix environment =
            (recorded.parallelBinary lastWord).binaryMatrix environment := by
        rw [parallelBinary_binaryMatrix, parallelBinary_binaryMatrix, earlier]
      rw [layeredWord, unitaryCircuit_binaryMatrix_seq, unitaryCircuit_binaryMatrix_seq]
      exact (regroup_matrix firstX firstZ firstDecode lastX lastZ decodingWord environment).trans
        combine

end

end QuantumAlg.SuperdenseCoding.Execution
