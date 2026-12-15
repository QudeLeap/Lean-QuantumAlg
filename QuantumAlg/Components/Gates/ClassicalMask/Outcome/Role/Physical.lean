/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical

/-! # Selected native products on the original physical wires and roles -/

namespace QuantumAlg.Gate.ClassicalMask

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (form : Selector.Form) (gate : UnitaryOperator (Qubits 1))
  (environment : oracles.Interpretation) (store : Store ctx)

private lemma roleLeaf_nativeWith_at
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (cell : CWriteRef ctx form.shape)
    (present : (roleLeafOfForm form wire qubit cell).entries ⊆
      (QuantumLayoutView.atomizedContext ctx).entries) :
    roleViewOperator (QuantumLayoutView.atomize ctx)
        ((roleLeafOfForm form wire qubit cell).nativeOperatorWith gate present environment
          ((QuantumLayoutView.atomize ctx).store store)) =
      if form.test (store.read (.storage cell.toCStorageRef)) then
        (Gate.singleQubitAt ctx.quantumLayout oracles gate wire qubit).matrix environment
      else 1 := by
  let view := QuantumLayoutView.atomize ctx
  let leaf := roleLeafOfForm form wire qubit cell
  let placed := Leaf.placedPosition leaf present
  have sameInput : Leaf.placedStorage leaf present = view.storage cell.toCStorageRef :=
    CStorageRef.storageRef_eq_of_key _ _ rfl
  have sameRead := view.store_read store cell.toCStorageRef
  have sameTest : leaf.form.test ((view.store store).read
      (.storage (Leaf.placedStorage leaf present))) =
      form.test (store.read (.storage cell.toCStorageRef)) := by
    rw [sameInput]
    exact congrArg form.test sameRead
  have sameWire : ctx.quantumLayout.wire wire =
      (QuantumLayoutView.atomizedContext ctx).quantumLayout.wire placed :=
    (Leaf.placedPosition_wire leaf present).symm
  change roleViewOperator view (leaf.nativeOperatorWith gate present environment
    (view.store store)) = _
  unfold Leaf.nativeOperatorWith
  rw [sameTest]
  split_ifs
  · exact wireList_native_matrixWith gate ctx.quantumWires
      (QuantumLayoutView.atomizedContext ctx).quantumWires ctx.identitiesNodup
      (QuantumLayoutView.atomizedContext ctx).identitiesNodup view.quantumWires_eq
      wire placed sameWire qubit _ environment
  · exact UnitaryOperator.unitaryOperator_reindex_one _

variable {count : Nat}
  (wires : Fin count ↪ Fin ctx.systemCount)
  (qubits : ∀ index, (ctx.quantumLayout.wire (wires index)).dimension = 2)
  (cells : Fin count → CWriteRef ctx form.shape)

/-- The ordered native product reads each corresponding cell on its original supplied wire. -/
lemma roleProduct_nativeWith_at (indices : List (Fin count)) :
    ∀ (present : ∀ leaf ∈ indices.map
        (fun index => roleLeafOfForm form (wires index) (qubits index) (cells index)),
        leaf.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries),
      roleViewOperator (QuantumLayoutView.atomize ctx)
          (nativeProductWith gate environment ((QuantumLayoutView.atomize ctx).store store)
            (indices.map (fun index =>
              roleLeafOfForm form (wires index) (qubits index) (cells index))) present) =
        (indices.map fun index =>
          if form.test (store.read (.storage (cells index).toCStorageRef)) then
            (Gate.singleQubitAt ctx.quantumLayout oracles gate (wires index)
              (qubits index)).matrix environment
          else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil =>
      intro present
      exact UnitaryOperator.unitaryOperator_reindex_one _
  | cons index indices previous =>
      intro present
      let first := roleLeafOfForm form (wires index) (qubits index) (cells index)
      have tailPresent : ∀ item ∈ indices.map
          (fun i => roleLeafOfForm form (wires i) (qubits i) (cells i)),
          item.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries :=
        fun item member => present item (List.mem_cons_of_mem first member)
      simp only [List.map_cons, nativeProductWith, List.foldr_cons]
      unfold roleViewOperator
      rw [UnitaryOperator.unitaryOperator_reindex_mul]
      exact congrArg₂ (· * ·) (previous tailPresent)
        (roleLeaf_nativeWith_at form gate environment store (wires index) (qubits index)
          (cells index) (present first List.mem_cons_self))

end

end QuantumAlg.Gate.ClassicalMask
