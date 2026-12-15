/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Cells
import all QuantumAlg.Algorithms.Teleportation.Mathematics
import all QuantumAlg.Components.Gates.SingleQubit.Support
import all QuantumAlg.Components.Gates.SingleQubit.Last.Binary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-!
# Complete complex correction matrices on each original supplied triple

The coordinate map retains the value on every actual original physical wire.
The two Alice systems remain identity factors, and the original two result
cells select X followed by Z on Bob. The equalities include all off-diagonal
entries and the full complex phase; they require no product-state hypothesis.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback.Block

open Execution Gate.ClassicalMask

noncomputable section

private lemma equalWires (count : Nat) (block : Fin count) :
    (layout count block).wires = (context count block).quantumLayout.wires :=
  (context_wires count block).symm.trans (RuntimeCtx.quantumLayout_wires _).symm

/-- Big-endian labels for the same ordered complete physical records of the original block. -/
def binaryBasis (count : Nat) (block : Fin count) :
    (context count block).register.Index ≃ (Qubits 3).Index :=
  (basisOfEqualWires (layout count block) (context count block).quantumLayout
    (equalWires count block)).symm.trans (BinaryBasis.bigEndianEquiv 3)

/-- Decoding retains the finite value on every corresponding actual original physical system. -/
lemma binaryBasis_value (count : Nat) (block : Fin count) (label : Fin 8) (side : Fin 3) :
    (((binaryBasis count block).symm label) (position count block side)).val =
      ((BinaryBasis.bigEndianEquiv 3).symm label side).val :=
  basisOfEqualWires_value (layout count block) (context count block).quantumLayout
    (equalWires count block) ((BinaryBasis.bigEndianEquiv 3).symm label) side

private lemma outside_bob (count : Nat) (block : Fin count) (row column : Fin 8) :
    (∀ index : Fin (context count block).systemCount,
      index ≠ position count block 2 →
      (binaryBasis count block).symm row index = (binaryBasis count block).symm column index) ↔
    ∀ side : Fin 3, side ≠ 2 →
      (BinaryBasis.bigEndianEquiv 3).symm row side =
        (BinaryBasis.bigEndianEquiv 3).symm column side := by
  constructor
  · intro outside side different
    apply Fin.ext
    exact (binaryBasis_value count block row side).symm.trans
      ((congrArg Fin.val (outside (position count block side)
        (fun same => different ((position count block).injective same)))).trans
          (binaryBasis_value count block column side))
  · intro outside index different
    obtain ⟨side, rfl⟩ := (position count block).surjective index
    apply Fin.ext
    exact (binaryBasis_value count block row side).trans
      ((congrArg Fin.val (outside side
        (fun same => different (congrArg (position count block) same)))).trans
          (binaryBasis_value count block column side).symm)

private lemma scaled_indicator_congr {first second : Prop}
    (firstDecision : Decidable first) (secondDecision : Decidable second) {left right : ℂ}
    (values : left = right) (conditions : first ↔ second) :
    left * @ite ℂ first firstDecision 1 0 = right * @ite ℂ second secondDecision 1 0 := by
  cases firstDecision with
  | isTrue holds =>
    rw [ite_eq_left holds, ite_eq_left (conditions.mp holds), values]
  | isFalse absent =>
    have absentSecond : ¬ second := fun same => absent (conditions.mpr same)
    rw [ite_eq_right absent, ite_eq_right absentSecond, values]

private lemma single_entry (count : Nat) (block : Fin count)
    (operator : UnitaryOperator (Qubits 1)) {oracles : OracleModel}
    (environment : oracles.Interpretation) (row column : Fin 8) :
    ((Gate.singleQubitAt (context count block).quantumLayout oracles operator
      (position count block 2) (bob_qubit count block)).matrix environment)
        ((binaryBasis count block).symm row) ((binaryBasis count block).symm column) =
      ((1 : UnitaryOperator (Qubits 2)).tensor operator) row column := by
  have rowValue : Fin.cast (congrArg (fun size : ℕ+ => (size : Nat)) (bob_qubit count block))
      (((binaryBasis count block).symm row) (position count block 2)) =
      (BinaryBasis.bigEndianEquiv 3).symm row 2 :=
    Fin.ext (binaryBasis_value count block row 2)
  have columnValue : Fin.cast
      (congrArg (fun size : ℕ+ => (size : Nat)) (bob_qubit count block))
      (((binaryBasis count block).symm column) (position count block 2)) =
      (BinaryBasis.bigEndianEquiv 3).symm column 2 :=
    Fin.ext (binaryBasis_value count block column 2)
  calc
    _ = ((Gate.singleQubitAt (QuantumSignature.qubits 3).canonicalPlacement.layout
        oracles operator (Fin.last 2) rfl).binaryMatrix environment) row column := by
      change _ = ((Gate.singleQubitAt
        (QuantumSignature.qubits 3).canonicalPlacement.layout oracles operator
          (Fin.last 2) rfl).matrix
          environment) ((BinaryBasis.bigEndianEquiv 3).symm row)
            ((BinaryBasis.bigEndianEquiv 3).symm column)
      have physicalEntry := Gate.singleQubitAt_matrix_entry_outside
        (context count block).quantumLayout oracles operator (position count block 2)
        (bob_qubit count block) ((binaryBasis count block).symm row)
        ((binaryBasis count block).symm column) environment
      have canonicalEntry := Gate.singleQubitAt_matrix_entry_outside
        (QuantumSignature.qubits 3).canonicalPlacement.layout oracles operator (Fin.last 2)
        rfl ((BinaryBasis.bigEndianEquiv 3).symm row)
        ((BinaryBasis.bigEndianEquiv 3).symm column) environment
      have entries := congrArg₂ (fun (left right : Fin 2) => operator left right)
        rowValue columnValue
      refine physicalEntry.trans (Eq.trans ?_ canonicalEntry.symm)
      exact @scaled_indicator_congr _ _ _ _ _ _ entries (outside_bob count block row column)
    _ = _ := congrArg (fun matrix : UnitaryOperator (Qubits 3) => matrix row column)
      (Gate.singleQubitAt_last_binaryMatrix oracles 2 operator environment)

/-- The actual leaf's full matrix is selected by its actual original measured result cell. -/
lemma selectedOperator_matrix (count : Nat) (block : Fin count) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store (context count block))
    (original : Store (Parallel.context count)) (actual : ReadsOriginalCells count store original) :
    UnitaryOperator.reindex (binaryBasis count block)
        (Tree.nativeSelectedOperator operator environment (tree count block side) store) =
      (1 : UnitaryOperator (Qubits 2)).tensor
        (if decide ((original.read (.storage (cell count block side))).toFin = 1)
          then operator else 1) := by
  have read := actual (input count block side) block side (input_key count block side)
  change UnitaryOperator.reindex (binaryBasis count block)
    ((if decide ((store.read (.storage (input count block side))).toFin = 1)
      then Gate.singleQubitAt (context count block).quantumLayout oracles operator
        (position count block 2) (bob_qubit count block)
      else UnitaryCircuit.identity AlgorithmGate.model oracles
        (context count block).quantumLayout).matrix environment) = _
  rw [read]
  cases decide ((original.read (.storage (cell count block side))).toFin = 1) with
  | false =>
      simp only [Bool.false_eq_true, ite_false, UnitaryCircuit.identity_matrix,
        UnitaryOperator.unitaryOperator_reindex_one]
      apply Subtype.ext
      exact (HilbertOperator.one_tensor_one (m := 2) (n := 1)).symm
  | true =>
      simp only [ite_true]
      apply Subtype.ext
      funext row column
      exact single_entry count block operator environment row column

private lemma identity_tensor_mul (first second : UnitaryOperator (Qubits 1)) :
    ((1 : UnitaryOperator (Qubits 2)).tensor first) *
        ((1 : UnitaryOperator (Qubits 2)).tensor second) =
      (1 : UnitaryOperator (Qubits 2)).tensor (first * second) := by
  apply Subtype.ext
  change HilbertOperator.tensor (1 : HilbertOperator (Qubits 2))
      (first : HilbertOperator (Qubits 1)) *
    HilbertOperator.tensor (1 : HilbertOperator (Qubits 2))
      (second : HilbertOperator (Qubits 1)) = _
  rw [HilbertOperator.tensor_mul_tensor, Matrix.one_mul]
  rfl

/-- X then Z on Bob has exactly the original correction matrix, retaining its complete phase. -/
lemma correction_matrix (count : Nat) (block : Fin count) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store (context count block))
    (original : Store (Parallel.context count)) (actual : ReadsOriginalCells count store original) :
    UnitaryOperator.reindex (binaryBasis count block)
        (Tree.nativeSelectedOperator Gate.ZOp environment (tree count block 0) store *
          Tree.nativeSelectedOperator Gate.XOp environment (tree count block 1) store) =
      (1 : UnitaryOperator (Qubits 2)).tensor
        (teleportCorrection
          (decide ((original.read (.storage (cell count block 0))).toFin = 1))
          (decide ((original.read (.storage (cell count block 1))).toFin = 1))) := by
  rw [UnitaryOperator.unitaryOperator_reindex_mul,
    selectedOperator_matrix count block 0 Gate.ZOp environment store original actual,
    selectedOperator_matrix count block 1 Gate.XOp environment store original actual,
    identity_tensor_mul]
  rfl

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback.Block
