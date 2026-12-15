/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation.Start
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation.Tail
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Rotation
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Framing
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Union.Store.Laws
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace

/-! # The same complete operand record across all five actual rotation layers -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {control target : RuntimeCtx .quantum} {width : Nat}
    {oracles : OracleModel} {operations : ClassicalOpModel}
    (separate : RuntimeCtx.StorageDisjoint control target)
    (one : CInputRef target (.unsignedWord 1))
    (denominator : CInputRef target (.unsignedWord width))
    (controlWire : Fin control.systemCount) (targetWire : Fin target.systemCount)
    (controlQubit : (control.quantumLayout.wire controlWire).dimension = 2)
    (targetQubit : (target.quantumLayout.wire targetWire).dimension = 2)

/-- The actual pair Store is preserved and both native angle operands remain in the history. -/
def openRotationRecord (store : Store (control.disjointUnion target separate)) :
    Store (control.disjointUnion target separate) ×
      (openRotation (oracles := oracles) (operations := operations) separate one denominator
        controlWire targetWire controlQubit targetQubit).Path :=
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  Circuit.sequenceStoreRecord
    (openRotationStart (oracles := oracles) (operations := operations) separate one denominator
      controlWire targetWire controlQubit targetQubit)
    (openRotationTail site.one site.denominator site.left site.right site.different
      site.leftDim site.rightDim)
    (openRotationStartRecord separate one denominator controlWire targetWire controlQubit
      targetQubit)
    (openRotationTailRecord site.one site.denominator site.left site.right site.different
      site.leftDim site.rightDim) store

/-- The composite uses the four-layer tail on the same real Store as the parallel start. -/
def openRotationOperator (environment : oracles.Interpretation)
    (store : Store (control.disjointUnion target separate)) :
    UnitaryOperator (control.disjointUnion target separate).register :=
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  openRotationTailOperator site.one site.denominator site.left site.right site.different
    site.leftDim site.rightDim environment store *
    openRotationStartOperator separate one denominator controlWire targetWire controlQubit
      targetQubit environment store

/-- The original parallel and serial nodes give one complete arbitrary-Reference record. -/
lemma openRotation_executeStoreUnitaryRecord
    (environment : (ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width)
      oracles operations).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (control.disjointUnion target separate) Reference
      (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (openRotation separate one denominator controlWire targetWire controlQubit targetQubit)
      (openRotationRecord (oracles := oracles) (operations := operations) separate one
        denominator controlWire targetWire controlQubit targetQubit)
      (openRotationOperator separate one denominator controlWire targetWire
        controlQubit targetQubit environment.quantum) environment Reference state := by
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact Circuit.execute_sequenceStoreUnitaryRecord _ _ _ _ _ _ environment
    (openRotationStart_executeStoreUnitaryRecord separate one denominator controlWire targetWire
      controlQubit targetQubit environment)
    (openRotationTail_executeStoreUnitaryRecord site.one site.denominator site.left site.right
      site.different site.leftDim site.rightDim environment) Reference state

private lemma right_operand_read (store : Store (control.disjointUnion target separate))
    {shape : CShape} (input : CInputRef target shape) :
    ((ContextEmbedding.alongUnionRight control target separate).store store).1.read input =
      store.read (ContextUnion.inputRight separate input) := by
  rw [ContextEmbedding.contextEmbedding_union_store_swap_value,
    ContextEmbedding.alongUnion_store]
  change (ContextUnion.split separate store).2.read input = _
  have stored := ContextUnion.contextUnion_read_join_right separate
    (ContextUnion.split separate store).1 (ContextUnion.split separate store).2 input
  rw [ContextUnion.join_split_store] at stored
  exact stored.symm

/-- Multiplication and both actual paths use the same operands in the two fixed modes. -/
lemma openRotation_sameWords (store : Store (control.disjointUnion target separate)) :
    let actual := (openRotationRecord (oracles := oracles) (operations := operations)
      separate one denominator controlWire targetWire controlQubit targetQubit store).2
    actual.1.2 = actual.2.2.1 := by
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  change (rotationApplication one denominator 1 targetWire targetQubit).readWords
      (((ContextEmbedding.alongUnionRight control target separate).store store).1) =
    (rotationApplication site.one site.denominator 2 site.right site.rightDim).readWords store
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg CShape.Value.toNat (right_operand_read separate store one)
  · exact congrArg CShape.Value.toNat (right_operand_read separate store denominator)

private lemma left_position :
    (ContextEmbedding.alongUnion control target separate).position controlWire =
      ContextUnion.leftPosition control target separate controlWire := by
  apply (control.disjointUnion target separate).quantumLayout.position_eq_of_identity_eq
  rw [ContextEmbedding.contextEmbedding_position_wire, ContextUnion.contextUnion_left_wire]
  rfl

private lemma right_position :
    (ContextEmbedding.alongUnionRight control target separate).position targetWire =
      ContextUnion.rightPosition control target separate targetWire := by
  apply (control.disjointUnion target separate).quantumLayout.position_eq_of_identity_eq
  rw [ContextEmbedding.contextEmbedding_position_wire, ContextUnion.contextUnion_right_wire]
  rfl

private lemma singleQubit_matrix_at_same_position {count : Nat} (layout : QuantumLayout count)
    (oracles : OracleModel) (environment : oracles.Interpretation)
    (operator : UnitaryOperator (Qubits 1)) {first second : Fin count}
    (same : first = second) (firstQubit : (layout.wire first).dimension = 2)
    (secondQubit : (layout.wire second).dimension = 2) :
    (Gate.singleQubitAt layout oracles operator first firstQubit).matrix environment =
      (Gate.singleQubitAt layout oracles operator second secondQubit).matrix environment := by
  subst second
  rfl

/-- Exactly the original six native factors act at their actual control and target positions. -/
lemma openRotationOperator_eq_factors (environment : oracles.Interpretation)
    (store : Store (control.disjointUnion target separate)) :
    let site := joinedRotation separate one denominator controlWire targetWire controlQubit
      targetQubit
    let layout := (control.disjointUnion target separate).quantumLayout
    let words := (rotationApplication site.one site.denominator 2 site.right
      site.rightDim).readWords store
    let angle := AlgorithmGate.Ratio.angle words.1.val words.2.val
    let cnot := (Gate.cnotAt layout oracles site.left site.right
      site.different site.leftDim site.rightDim).matrix environment
    let x := (Gate.singleQubitAt layout oracles Gate.XOp site.left
      site.leftDim).matrix environment
    let half angle := (Gate.singleQubitAt layout oracles
      (rotYOp angle) site.right site.rightDim).matrix environment
    openRotationOperator separate one denominator controlWire targetWire
      controlQubit targetQubit environment store =
      ((x * cnot) * half (-(angle / 2))) * cnot * (half (angle / 2) * x) := by
  dsimp only [openRotationOperator]
  rw [openRotationTailOperator_eq_matrix, openRotationStartOperator_eq_matrix]
  have same := openRotation_sameWords (oracles := oracles) (operations := ClassicalOpModel.empty)
    separate one denominator controlWire targetWire controlQubit targetQubit store
  let site := joinedRotation separate one denominator controlWire targetWire controlQubit
    targetQubit
  change (rotationApplication one denominator 1 targetWire targetQubit).readWords
      (((ContextEmbedding.alongUnionRight control target separate).store store).1) =
    (rotationApplication site.one site.denominator 2 site.right site.rightDim).readWords store
      at same
  let layout := (control.disjointUnion target separate).quantumLayout
  rw [same, singleQubit_matrix_at_same_position layout oracles environment _
    (left_position separate controlWire) _ site.leftDim,
    singleQubit_matrix_at_same_position layout oracles environment _
      (right_position separate targetWire) _ site.rightDim]
  rfl

/-- Both half rotations and the fixed native gates emit the literal original trace. -/
lemma openRotation_eventTrace
    (path : (openRotation (oracles := oracles) (operations := operations)
      separate one denominator controlWire targetWire controlQubit targetQubit).Path) :
    (openRotation (oracles := oracles) (operations := operations) separate one denominator
      controlWire targetWire controlQubit targetQubit).eventTrace path =
      [.gate .singleQubit, .gate .singleQubit, .gate .cnot,
        .gate .singleQubit, .gate .cnot, .gate .singleQubit] := rfl

/-- The complete actual rotation has one parallel layer followed by four serial layers. -/
lemma openRotation_quantumTime
    (path : (openRotation (oracles := oracles) (operations := operations)
      separate one denominator controlWire targetWire controlQubit targetQubit).Path) :
    (openRotation (oracles := oracles) (operations := operations) separate one denominator
      controlWire targetWire controlQubit targetQubit).quantumTime path = 5 := rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
