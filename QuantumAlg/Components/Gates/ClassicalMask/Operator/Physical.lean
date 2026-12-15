/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.Control.Operator
import all QuantumAlg.Components.Gates.SingleQubit.Product
import Mathlib.Data.List.FinRange

/-!
# The actual allocated correction's native mask on the original bank

The already executed strict owned scope restores the same ordered physical
wires. Its selected matrix is identified with the independent original-bank
native mask, with its exact phase. Actual copied-cell values select all logical
positions, including high positions. Every other physical system stays in the
same full register, without an initialization or separability hypothesis.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma wireList_native_matrixWith (gate : UnitaryOperator (Qubits 1))
    (first second : List QuantumWire)
    (firstDistinct : (first.map QuantumWire.identity).Nodup)
    (secondDistinct : (second.map QuantumWire.identity).Nodup) (same : first = second)
    (firstPosition : Fin first.length) (secondPosition : Fin second.length)
    (sameWire : first.get firstPosition = second.get secondPosition)
    (firstQubit : (first.get firstPosition).dimension = 2)
    (secondQubit : (second.get secondPosition).dimension = 2)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    UnitaryOperator.reindex
        (Equiv.cast (congrArg Register.Index
          (congrArg OwnedLayoutView.wireListRegister same))).symm
        ((Gate.singleQubitAt (QuantumLayout.ofWires second secondDistinct) oracles gate
          secondPosition secondQubit).matrix environment) =
      (Gate.singleQubitAt (QuantumLayout.ofWires first firstDistinct) oracles gate
        firstPosition firstQubit).matrix environment := by
  cases same
  have positionSame : secondPosition = firstPosition :=
    (QuantumLayout.ofWires first firstDistinct).position_eq_of_identity_eq
      (congrArg QuantumWire.identity sameWire.symm)
  subst secondPosition
  apply Subtype.ext
  rfl

private lemma ownedViewOperator_nativeWith {original viewed : RuntimeCtx .quantum}
    (gate : UnitaryOperator (Qubits 1))
    (view : OwnedLayoutView original viewed)
    (originalPosition : Fin original.systemCount) (viewedPosition : Fin viewed.systemCount)
    (sameWire : original.quantumLayout.wire originalPosition =
      viewed.quantumLayout.wire viewedPosition)
    (originalQubit : (original.quantumLayout.wire originalPosition).dimension = 2)
    (viewedQubit : (viewed.quantumLayout.wire viewedPosition).dimension = 2)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    ownedViewOperator view
        ((Gate.singleQubitAt viewed.quantumLayout oracles gate viewedPosition
          viewedQubit).matrix environment) =
      (Gate.singleQubitAt original.quantumLayout oracles gate originalPosition
        originalQubit).matrix environment :=
  wireList_native_matrixWith gate original.quantumWires viewed.quantumWires
    original.identitiesNodup viewed.identitiesNodup view.quantumWires_eq
    originalPosition viewedPosition sameWire originalQubit viewedQubit environment

private lemma ownedViewOperator_one {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) : ownedViewOperator view 1 = 1 :=
  UnitaryOperator.unitaryOperator_reindex_one _

private lemma ownedViewOperator_mul {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (first second : UnitaryOperator viewed.register) :
    ownedViewOperator view (first * second) =
      ownedViewOperator view first * ownedViewOperator view second :=
  UnitaryOperator.unitaryOperator_reindex_mul _ _ _

private lemma ownedView_test {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (form : Selector.Form)
    (placed : CStorageRef viewed form.shape) (source : CStorageRef original form.shape)
    (same : placed = view.storage source) (store : Store original) :
    form.test ((view.store store).read (.storage placed)) =
      form.test (store.read (.storage source)) :=
  congrArg form.test
    ((congrArg (fun input : CStorageRef viewed form.shape =>
      (view.store store).read (.storage input)) same).trans (view.store_read store source))

private lemma allocatedLeaf_original_nativeWith {ctx : RuntimeCtx .quantum} {width : Nat}
    (gate : UnitaryOperator (Qubits 1))
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width)) (index : Fin width)
    (present : (allocatedLeaf target cells index).entries ⊆ target.slicedContext.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    ownedViewOperator target.sliceView
        ((allocatedLeaf target cells index).nativeOperatorWith gate present environment
          (target.sliceView.store store)) =
      if (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool then
        (Gate.singleQubitAt ctx.quantumLayout oracles gate (target.contextPosition index)
          (target.ownedTarget_contextPosition_qubit index)).matrix environment
      else 1 := by
  have sameInput : Leaf.placedStorage (allocatedLeaf target cells index) present =
      target.sliceView.storage (workspaceBit cells index).toCStorageRef :=
    CStorageRef.storageRef_eq_of_key _ _ rfl
  have sameWire : ctx.quantumLayout.wire (target.contextPosition index) =
      target.slicedContext.quantumLayout.wire
        (Leaf.placedPosition (allocatedLeaf target cells index) present) :=
    (target.ownedTarget_contextPosition_wire index).trans
      (Leaf.placedPosition_wire (allocatedLeaf target cells index) present).symm
  have sameTest : (allocatedLeaf target cells index).form.test
      ((target.sliceView.store store).read (.storage
        (Leaf.placedStorage (allocatedLeaf target cells index) present))) =
      (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool :=
    ownedView_test target.sliceView (allocatedLeaf target cells index).form
      (Leaf.placedStorage (allocatedLeaf target cells index) present)
      (workspaceBit cells index).toCStorageRef sameInput store
  unfold Leaf.nativeOperatorWith
  rw [sameTest]
  split_ifs
  · exact ownedViewOperator_nativeWith gate target.sliceView _ _ sameWire _ _ environment
  · exact ownedViewOperator_one target.sliceView

private lemma nativeProduct_map_originalWith {original viewed : RuntimeCtx .quantum}
    (gate : UnitaryOperator (Qubits 1))
    (view : OwnedLayoutView original viewed) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store original)
    {Index : Type} (leaf : Index → Leaf) (operator : Index → UnitaryOperator original.register)
    (indices : List Index) :
    ∀ (present : ∀ item ∈ indices.map leaf, item.entries ⊆ viewed.entries),
      (∀ index (member : index ∈ indices), ownedViewOperator view
        ((leaf index).nativeOperatorWith gate
          (present _ (List.mem_map.mpr ⟨index, member, rfl⟩)) environment (view.store store)) =
            operator index) →
      ownedViewOperator view
          (nativeProductWith gate environment (view.store store) (indices.map leaf) present) =
        (indices.map operator).foldr (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil =>
      intro present each
      exact ownedViewOperator_one view
  | cons index indices ih =>
      intro present each
      have tailPresent : ∀ item ∈ indices.map leaf, item.entries ⊆ viewed.entries :=
        fun item member => present item (List.mem_cons_of_mem (leaf index) member)
      have tailEach : ∀ later (member : later ∈ indices), ownedViewOperator view
          ((leaf later).nativeOperatorWith gate
            (tailPresent _ (List.mem_map.mpr ⟨later, member, rfl⟩)) environment
              (view.store store)) = operator later :=
        fun later member => each later (List.mem_cons_of_mem index member)
      simp only [List.map_cons, nativeProductWith, List.foldr_cons]
      rw [ownedViewOperator_mul, ih tailPresent tailEach, each index List.mem_cons_self]

/-- The real correction's selected operator is exactly the independent native mask on the original
bank, reading every actual copied bit and preserving the full spectator register and phase. -/
lemma allocatedSelectedOperatorWith_eq_maskedProduct
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (gate : UnitaryOperator (Qubits 1)) (target : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    let view := target.sliceView
    let place := ContextEmbedding.alongPermutation (allocatedPartition_covers target cells distinct)
    ownedViewOperator view (Tree.liftSelectedOperator place
      (Tree.selectedOperatorWith gate environment (allocatedTree target cells distinct)
        (place.store (view.store store)).1)) =
      Gate.maskedProduct ctx.quantumLayout oracles gate target.contextPosition
        target.ownedTarget_contextPosition_qubit
        (fun index => (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool)
        environment := by
  dsimp only [Tree.liftSelectedOperator]
  rw [allocatedTree_selected_nativeWith]
  let operator (index : Fin width) : UnitaryOperator ctx.register :=
    if (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool then
      (Gate.singleQubitAt ctx.quantumLayout oracles gate (target.contextPosition index)
        (target.ownedTarget_contextPosition_qubit index)).matrix environment
    else 1
  have present : ∀ leaf ∈ (List.finRange width).map (allocatedLeaf target cells),
      leaf.entries ⊆ target.slicedContext.entries := by
    intro leaf member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact allocatedLeaf_entries_present target cells index
  have each (index : Fin width) (member : index ∈ List.finRange width) :
      ownedViewOperator target.sliceView
          ((allocatedLeaf target cells index).nativeOperatorWith gate
            (present _ (List.mem_map.mpr ⟨index, member, rfl⟩)) environment
              (target.sliceView.store store)) = operator index :=
    allocatedLeaf_original_nativeWith gate target cells index _ environment store
  have combined := nativeProduct_map_originalWith gate target.sliceView environment store
    (allocatedLeaf target cells) operator (List.finRange width) present each
  simpa only [allocatedLeaves, List.ofFn_eq_map, Gate.maskedProduct, operator]
    using combined

private lemma wireList_native_matrix (first second : List QuantumWire)
    (firstDistinct : (first.map QuantumWire.identity).Nodup)
    (secondDistinct : (second.map QuantumWire.identity).Nodup) (same : first = second)
    (firstPosition : Fin first.length) (secondPosition : Fin second.length)
    (sameWire : first.get firstPosition = second.get secondPosition)
    (firstQubit : (first.get firstPosition).dimension = 2)
    (secondQubit : (second.get secondPosition).dimension = 2)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    UnitaryOperator.reindex
        (Equiv.cast (congrArg Register.Index
          (congrArg OwnedLayoutView.wireListRegister same))).symm
        ((Gate.singleQubitAt (QuantumLayout.ofWires second secondDistinct) oracles Gate.XOp
          secondPosition secondQubit).matrix environment) =
      (Gate.singleQubitAt (QuantumLayout.ofWires first firstDistinct) oracles Gate.XOp
        firstPosition firstQubit).matrix environment :=
  wireList_native_matrixWith Gate.XOp first second firstDistinct secondDistinct same firstPosition
    secondPosition sameWire firstQubit secondQubit environment

private lemma ownedViewOperator_native {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed)
    (originalPosition : Fin original.systemCount) (viewedPosition : Fin viewed.systemCount)
    (sameWire : original.quantumLayout.wire originalPosition =
      viewed.quantumLayout.wire viewedPosition)
    (originalQubit : (original.quantumLayout.wire originalPosition).dimension = 2)
    (viewedQubit : (viewed.quantumLayout.wire viewedPosition).dimension = 2)
    {oracles : OracleModel} (environment : oracles.Interpretation) :
    ownedViewOperator view
        ((Gate.singleQubitAt viewed.quantumLayout oracles Gate.XOp viewedPosition
          viewedQubit).matrix environment) =
      (Gate.singleQubitAt original.quantumLayout oracles Gate.XOp originalPosition
        originalQubit).matrix environment :=
  ownedViewOperator_nativeWith Gate.XOp view originalPosition viewedPosition sameWire originalQubit
    viewedQubit environment

private lemma nativeProduct_map_original {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store original)
    {Index : Type} (leaf : Index → Leaf) (operator : Index → UnitaryOperator original.register)
    (indices : List Index) :
    ∀ (present : ∀ item ∈ indices.map leaf, item.entries ⊆ viewed.entries),
      (∀ index (member : index ∈ indices), ownedViewOperator view
        ((leaf index).nativeOperator
          (present _ (List.mem_map.mpr ⟨index, member, rfl⟩)) environment (view.store store)) =
            operator index) →
      ownedViewOperator view
          (nativeProduct environment (view.store store) (indices.map leaf) present) =
        (indices.map operator).foldr (fun operation accumulated => accumulated * operation) 1 := by
  intro present each
  have eachWith (index : Index) (member : index ∈ indices) :
      ownedViewOperator view ((leaf index).nativeOperatorWith Gate.XOp
        (present _ (List.mem_map.mpr ⟨index, member, rfl⟩)) environment (view.store store)) =
          operator index := by
    simpa only [Leaf.nativeOperatorWith, Leaf.nativeOperator] using each index member
  simpa only [nativeProductWith_x] using
    nativeProduct_map_originalWith Gate.XOp view environment store leaf operator indices
      present eachWith

/-- The real correction's selected operator is exactly the independent native mask on the original
bank, reading every actual copied bit and preserving the full spectator register and phase. -/
public lemma allocatedSelectedOperator_eq_nativeMaskOperator
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    allocatedSelectedOperator target cells distinct environment store =
      target.nativeMaskOperator environment
        (fun index => (store.read (.storage (workspaceBit cells index).toCStorageRef)).toBool) := by
  unfold allocatedSelectedOperator embeddedSelectedOperator
  simpa only [Tree.selectedOperatorWith_x, Gate.maskedProduct, OwnedTarget.nativeMaskOperator]
    using allocatedSelectedOperatorWith_eq_maskedProduct Gate.XOp target cells distinct
      environment store

end

end QuantumAlg.Gate.ClassicalMask
