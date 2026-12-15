/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ResultCell.Load
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Physical
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Record
import all QuantumAlg.Algorithms.SuperdenseCoding.Word
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Physical
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary

/-! # Exact result-cell controlled operations on the original physical wires -/

namespace QuantumAlg.SuperdenseCoding.Execution

open QuantumAlg.Execution Gate Gate.ClassicalMask

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (count : Nat)
variable (gate : UnitaryOperator (Qubits 1))

private abbrev resultControlOperator (environment : controlledModel.Environment) :=
  partitionOperator (resultControlView count) (resultControlLeaves count)
    (resultControlFrame count) (resultControlCovers count) gate environment

private lemma resultControlLeaf_present (leaf : Leaf) (member : leaf ∈ resultControlLeaves count) :
    leaf.entries ⊆ (QuantumLayoutView.atomizedContext (context count)).entries :=
  fun _ inLeaf => roleLeavesOfForm_present .outcome (aliceWires count)
    (controlQubits count) (encoderSlot count) (List.mem_flatMap.mpr ⟨leaf, member, inLeaf⟩)

private lemma nativeSelectedOperator_eq {localCtx : RuntimeCtx .quantum}
    {oracles : OracleModel} (operator : UnitaryOperator (Qubits 1))
    (environment : oracles.Interpretation) (tree : Tree localCtx) :
    ∀ store, Tree.nativeSelectedOperator operator environment tree store =
      Tree.selectedOperatorWith operator environment tree store := by
  induction tree with
  | empty => intro store; rfl
  | leaf => intro store; rfl
  | pair separate first second firstIH secondIH =>
      intro store
      simp only [Tree.nativeSelectedOperator, Tree.selectedOperatorWith, firstIH, secondIH]

private lemma resultControlOperator_eq_physical (environment : controlledModel.Environment)
    (store : Store (context count)) :
    resultControlOperator count gate environment store =
      selectedPhysicalProduct (aliceWires count) (controlQubits count) gate environment
        (fun index => Selector.Form.outcome.test
          (store.read (.storage (encoderSlot count index).toCStorageRef))) := by
  let view := resultControlView count
  let leaves := resultControlLeaves count
  let frame := resultControlFrame count
  let covers := resultControlCovers count
  let tree := treeFromPartition leaves frame covers
  let placement : ContextEmbedding (partitionTreeCtx tree) (QuantumLayoutView.atomizedContext
      (context count)) := ContextEmbedding.alongPermutation covers
  let atomized := view.store store
  let child := (placement.store atomized).1
  have agreement := nativeSelectedOperator_eq gate environment.quantum tree child
  have lifted := congrArg (Tree.liftSelectedOperator placement) agreement
  have product := maskPartition_selected_nativeWith gate leaves frame covers
    (resultControlLeaf_present count) environment.quantum atomized
  have present : ∀ item ∈ (List.finRange count).map (fun index =>
      roleLeafOfForm .outcome (aliceWires count index) (controlQubits count index)
        (encoderSlot count index)),
      item.entries ⊆ (QuantumLayoutView.atomizedContext (context count)).entries := by
    intro item member
    apply resultControlLeaf_present count item
    simpa only [resultControlLeaves, roleLeavesOfForm, List.ofFn_eq_map] using member
  have physical := roleProduct_nativeWith_at .outcome gate environment.quantum store
    (aliceWires count) (controlQubits count) (encoderSlot count) (List.finRange count) present
  refine (congrArg (roleViewOperator view) (lifted.trans product)).trans ?_
  simpa only [selectedPhysicalProduct, leaves, resultControlLeaves, roleLeavesOfForm,
    List.ofFn_eq_map] using physical

private def outcomeLayerRecord (second : Bool) (store : Store (context count)) :
    Store (context count) × (outcomeEncodingLayer count second gate).Path :=
  let loaded := loadRecord count second store
  let selected := partitionPath (resultControlView count) (resultControlLeaves count)
    (resultControlFrame count) (resultControlCovers count) gate loaded.1
  (loaded.1, (loaded.2, selected))

private def outcomeLayerOperator (second : Bool) (environment : controlledModel.Environment)
    (store : Store (context count)) : UnitaryOperator (context count).register :=
  resultControlOperator count gate environment (loadRecord count second store).1

private lemma outcome_test_value (value : CShape.Value (.finite 2)) :
    Selector.Form.outcome.test value = decide (value.toFin.val = 1) := by
  let finite := value.toFin
  change decide (finite = 1) = decide (finite.val = 1)
  exact Bool.decide_congr ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩

/-- The exact operations on the initial physical wires are selected by the borrowed message. -/
private lemma outcomeLayerOperator_eq (second : Bool)
    (environment : controlledModel.Environment) (store : Store (context count)) :
    outcomeLayerOperator count gate second environment store =
      selectedPhysicalProduct (aliceWires count) (controlQubits count) gate environment
        (fun index => if second then (storedBits (store.read (messageInput count)) index).2
          else (storedBits (store.read (messageInput count)) index).1) := by
  refine (resultControlOperator_eq_physical count gate environment
    (loadRecord count second store).1).trans ?_
  apply congrArg (selectedPhysicalProduct (aliceWires count) (controlQubits count) gate
    environment)
  funext index
  refine (congrArg Selector.Form.outcome.test
    (loaded_read_slot count second store index)).trans ?_
  refine (outcome_test_value (store.read (encoderSource count second index))).trans ?_
  cases second <;> rfl

/-- Actual copies and both selected Pauli arms retain the complete reference matrix. -/
private lemma outcomeEncodingLayer_execute (second : Bool)
    (environment : controlledModel.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context count) Reference (controlledModel.HiddenState × History)) :
    (outcomeEncodingLayer count second gate).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (outcomeLayerOperator count gate second environment entry.1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let final := outcomeLayerRecord count gate second entry.1
          (final.1, (entry.2.1, (entry.2.2, final.2))) := by
  change ((loadEncoderSlots count second).seq (resultCellMask count gate)).execute
    environment Reference state = _
  rw [Circuit.execute_seq, loadEncoderSlots_execute,
    nativePartition_execute (resultControlView count) (resultControlLeaves count)
      (resultControlFrame count) (resultControlCovers count) gate]
  rw [ExecutionState.applyUnitary_mapClassical_instances (result := Classical.decEq _)]
  simp only [State.mapHistory]
  repeat' rw [ExecutionState.executionState_mapClassical_comp_instances
    (result := Classical.decEq _)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.SuperdenseCoding.Execution
