/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Core.Execution.QubitReadouts
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Correction.Product

/-! # The fixed bank reset correction's full physical operator -/

namespace QuantumAlg.ZReset.BankParallel.Correction

open Execution Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel}

private lemma roleLeaf_original_native
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (cell : CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation)
    (store : Store ctx)
    (present : (roleLeaf wire qubit cell).entries ⊆
      (QuantumLayoutView.atomizedContext ctx).entries) :
    roleViewOperator (QuantumLayoutView.atomize ctx)
        ((roleLeaf wire qubit cell).nativeOperator present environment
          ((QuantumLayoutView.atomize ctx).store store)) =
      if decide ((store.read (.storage cell.toCStorageRef)).toFin = 1) then
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit).matrix environment
      else 1 := by
  let view := QuantumLayoutView.atomize ctx
  let leaf := roleLeaf wire qubit cell
  let placed := Leaf.placedPosition leaf present
  have sameInput : Leaf.placedStorage leaf present = view.storage cell.toCStorageRef :=
    CStorageRef.storageRef_eq_of_key _ _ rfl
  have sameRead := view.store_read store cell.toCStorageRef
  have sameTest : leaf.form.test ((view.store store).read
      (.storage (Leaf.placedStorage leaf present))) =
      decide ((store.read (.storage cell.toCStorageRef)).toFin = 1) := by
    change decide (((view.store store).read
      (.storage (Leaf.placedStorage leaf present))).toFin = 1) = _
    rw [sameInput]
    exact congrArg (fun result : (CShape.finite 2).Value => decide (result.toFin = 1)) sameRead
  have sameWire : ctx.quantumLayout.wire wire =
      (QuantumLayoutView.atomizedContext ctx).quantumLayout.wire placed :=
    (Leaf.placedPosition_wire leaf present).symm
  change roleViewOperator view (leaf.nativeOperator present environment (view.store store)) = _
  unfold Leaf.nativeOperator
  rw [sameTest]
  split_ifs
  · exact wireList_native_matrix ctx.quantumWires
      (QuantumLayoutView.atomizedContext ctx).quantumWires ctx.identitiesNodup
      (QuantumLayoutView.atomizedContext ctx).identitiesNodup view.quantumWires_eq
      wire placed sameWire qubit _ environment
  · exact UnitaryOperator.unitaryOperator_reindex_one _

private lemma roleProduct_original {width : Nat}
    (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ index, (ctx.quantumLayout.wire (wires index)).dimension = 2)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (store : Store ctx)
    (indices : List (Fin width)) :
    ∀ (present : ∀ leaf ∈ indices.map
        (fun wire => roleLeaf (wires wire) (qubits wire) (cells wire)),
        leaf.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries),
      roleViewOperator (QuantumLayoutView.atomize ctx)
          (nativeProduct environment ((QuantumLayoutView.atomize ctx).store store)
            (indices.map (fun wire => roleLeaf (wires wire) (qubits wire) (cells wire))) present) =
        (indices.map fun wire =>
          if decide ((store.read (.storage (cells wire).toCStorageRef)).toFin = 1) then
            (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp
              (wires wire) (qubits wire)).matrix environment
          else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil =>
    intro present
    exact UnitaryOperator.unitaryOperator_reindex_one _
  | cons wire indices ih =>
    intro present
    let leaf := roleLeaf (wires wire) (qubits wire) (cells wire)
    have tailPresent : ∀ item ∈ indices.map
        (fun wire => roleLeaf (wires wire) (qubits wire) (cells wire)),
        item.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries :=
      fun item member => present item (List.mem_cons_of_mem leaf member)
    simp only [List.map_cons, nativeProduct, List.foldr_cons]
    unfold roleViewOperator
    rw [UnitaryOperator.unitaryOperator_reindex_mul]
    exact congrArg₂ (· * ·) (ih tailPresent)
      (roleLeaf_original_native (wires wire) (qubits wire) (cells wire) environment store
        (present leaf List.mem_cons_self))

/-- The placed correction applies each selected physical wire and leaves its complement fixed. -/
lemma roleSelectedOperator_physical_fold {width : Nat}
    (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ wire, (ctx.quantumLayout.wire (wires wire)).dimension = 2)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun wire => (cells wire).key))
    (environment : oracles.Interpretation) (store : Store ctx) :
    roleSelectedOperator wires qubits cells distinct environment store =
      (List.ofFn fun wire =>
        if decide ((store.read (.storage (cells wire).toCStorageRef)).toFin = 1) then
          (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (wires wire) (qubits wire)).matrix
            environment
        else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  let leaves := roleLeaves wires qubits cells
  have present : ∀ leaf ∈ leaves, leaf.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries :=
    fun leaf member _ entry => roleLeavesOfForm_present .outcome wires qubits cells
      (List.mem_flatMap.mpr ⟨leaf, member, entry⟩)
  have selected := maskPartition_selected_native leaves (roleFrame wires qubits cells)
    (rolePartition_covers wires qubits cells distinct) present environment
    ((QuantumLayoutView.atomize ctx).store store)
  unfold roleSelectedOperator embeddedSelectedOperator Tree.liftSelectedOperator roleTree
  rw [selected]
  have combined := roleProduct_original wires qubits cells environment store
    (List.finRange width)
    (fun leaf member => present leaf (by
      simpa only [leaves, roleLeaves, roleLeavesOfForm, roleLeaf, List.ofFn_eq_map]
        using member))
  simpa only [leaves, roleLeaves, roleLeavesOfForm, roleLeaf, List.ofFn_eq_map]
    using combined

private lemma program_physical_fold
    (qubits : ∀ wire, (ctx.quantumLayout.wire wire).dimension = 2)
    (selected : Fin ctx.systemCount → Bool) (environment : oracles.Interpretation) :
    (program ctx.quantumLayout qubits oracles selected).matrix environment =
      (List.ofFn fun wire =>
        if selected wire then
          (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire (qubits wire)).matrix
            environment
        else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  let source := Gate.HadamardLayer.layout ctx.systemCount
  let wires := Function.Embedding.refl (Fin ctx.systemCount)
  let addresses := (UnitaryCircuit.addressPermutation source ctx.quantumLayout wires).toEmbedding
  let placement := UnitaryCircuit.relocatedPlacement source ctx.quantumLayout wires
    (dimensions ctx.quantumLayout qubits)
  rw [program, UnitaryCircuit.placeAt_matrix, UnitaryCircuit.operatorAt]
  have reindex_same : UnitaryOperator.reindex (QuantumLayout.relabelBasis source addresses)
      ((layer oracles ctx.systemCount selected).matrix environment) =
        (layer oracles ctx.systemCount selected).matrix environment := by
    apply Subtype.ext
    funext row column
    rfl
  rw [reindex_same]
  exact layer_lift_nativeProduct ctx.quantumLayout oracles addresses ctx.systemCount
    placement selected environment

/-- The real fixed arms apply the bank reset's full complex operator for every supplied Store. -/
lemma roleSelectedOperator_eq_program {width : Nat}
    (positions : Fin width ≃ Fin ctx.systemCount)
    (qubits : ∀ wire, (ctx.quantumLayout.wire wire).dimension = 2)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun i => (cells i).key))
    (environment : oracles.Interpretation) (store : Store ctx) :
    roleSelectedOperator (Function.Embedding.refl _) qubits
        (fun wire => cells (positions.symm wire)) (distinct.comp positions.symm.injective)
        environment store =
      (program ctx.quantumLayout qubits oracles (fun wire =>
        QubitReadouts.mask (store.read (QubitReadouts.input cells)) (positions.symm wire))).matrix
          environment := by
  let wires : Fin ctx.systemCount ↪ Fin ctx.systemCount := Function.Embedding.refl _
  have corrected := roleSelectedOperator_physical_fold wires
    (fun wire => show (ctx.quantumLayout.wire (wires wire)).dimension = 2 from qubits wire)
    (fun wire => cells (positions.symm wire)) (distinct.comp positions.symm.injective)
    environment store
  refine corrected.trans (Eq.trans ?_ (program_physical_fold qubits _ environment).symm)
  have same (wire : Fin ctx.systemCount) :
      decide ((store.read (.storage (cells (positions.symm wire)).toCStorageRef)).toFin = 1) =
        QubitReadouts.mask (store.read (QubitReadouts.input cells)) (positions.symm wire) := by
    let value := (store.read (.storage (cells (positions.symm wire)).toCStorageRef)).toFin
    change decide (value = 1) = decide (value.val = 1)
    exact Bool.decide_congr ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩
  simp only [wires, Function.Embedding.refl_apply, same]

end

end QuantumAlg.ZReset.BankParallel.Correction
