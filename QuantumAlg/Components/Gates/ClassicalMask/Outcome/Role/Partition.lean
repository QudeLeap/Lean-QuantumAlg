/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Core.Base.Accounting.Context.LayoutView.Atomization
import all QuantumAlg.Components.Gates.ClassicalMask.Resources
import all QuantumAlg.Core.Execution.Circuit.LayoutView

/-! # Distinct fixed outcome arms on arbitrary live qubit roles

Each actual outcome cell is paired with its original selected qubit in a
role-preserving atomized view. The generic parallel correction tree acts on
these disjoint two-entry contexts. Unselected entries form the original frame.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

section Forms

variable (form : Selector.Form)

/-- Pair one actual scalar input with its physical wire and unchanged role. -/
def roleLeafOfForm (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx form.shape) : Leaf where
  inputKey := output.key
  inputRole := output.role
  wire := ctx.quantumLayout.wire wire
  wireRole := (QuantumLayoutView.exists_role_at ctx wire).choose
  wireKey := QuantumLayoutView.markerKey ctx.canonicalFreshKey.id (ctx.quantumLayout.wire wire)
  qubit := qubit
  form := form
  separate := by
    intro same
    have member : output.key ∈ ctx.keys :=
      List.mem_map_of_mem output.toCStorageRef.present
    have bounded : output.key.id ≤ (ctx.keys.map StorageKey.id).foldr Nat.max 0 :=
      List.le_max_of_le' 0 (List.mem_map_of_mem member) le_rfl
    have ids := congrArg StorageKey.id same
    change output.key.id = (ctx.keys.map StorageKey.id).foldr Nat.max 0 + 1 +
      (ctx.quantumLayout.wire wire).identity at ids
    omega

/-- All role-preserving leaves remain in the same explicit atomized frame. -/
lemma roleLeafOfForm_present (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx form.shape) :
    (roleLeafOfForm form wire qubit output).entries
      ⊆ (QuantumLayoutView.atomizedContext ctx).entries := by
  intro entry present
  rcases List.mem_cons.mp present with same | rest
  · subst entry
    exact ((QuantumLayoutView.atomize ctx).storage_mem_iff output.key output.role form.shape).mp
      output.toCStorageRef.present
  · have same := List.mem_singleton.mp rest
    rw [same]
    exact QuantumLayoutView.single_mem_atomized
      (QuantumLayoutView.exists_role_at ctx wire).choose_spec

/-- Every physical index selects its actual operand cell. -/
def roleLeavesOfForm (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape) : List Leaf :=
  List.ofFn fun i => roleLeafOfForm form (wires i) (qubits i) (outputs i)

/-- The original roles make the actual leaf context equal to a sublist permutation of the view. -/
lemma roleLeavesOfForm_present (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape) :
    (roleLeavesOfForm form wires qubits outputs).flatMap Leaf.entries ⊆
      (QuantumLayoutView.atomizedContext ctx).entries := by
  intro entry member
  obtain ⟨leaf, inLeaves, inLeaf⟩ := List.mem_flatMap.mp member
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp inLeaves
  exact roleLeafOfForm_present form (wires i) (qubits i) (outputs i) inLeaf


/-- Actual selected singleton marker keys remain distinct from one another. -/
private lemma roleLeafOfForm_marker_injective (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape) :
    Function.Injective
      (fun i => (roleLeafOfForm form (wires i) (qubits i) (outputs i)).wireKey) := by
  intro first second same
  apply wires.injective
  apply ctx.quantumLayout.position_eq_of_identity_eq
  have ids := congrArg StorageKey.id same
  exact Nat.add_left_cancel ids

private lemma roleLeafOfForm_cell_marker_disjoint (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape) (cell wire : Fin width) :
    (roleLeafOfForm form (wires cell) (qubits cell) (outputs cell)).inputKey ≠
      (roleLeafOfForm form (wires wire) (qubits wire) (outputs wire)).wireKey := by
  exact (roleLeafOfForm form (wires wire) (qubits wire) (outputs cell)).separate

/-- Distinct actual outputs and positions give a disjoint parallel partition. -/
lemma roleLeavesOfForm_keys_nodup (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape)
    (distinct : Function.Injective (fun i => (outputs i).key)) :
    (((roleLeavesOfForm form wires qubits outputs).flatMap Leaf.entries).map RuntimeEntry.key).Nodup
      := by
  let leaves := roleLeavesOfForm form wires qubits outputs
  have cells : (leaves.map Leaf.inputKey).Nodup := by
    simpa only [leaves, roleLeavesOfForm, List.map_ofFn, Function.comp_def, roleLeafOfForm] using
      List.nodup_ofFn.mpr distinct
  have markers : (leaves.map Leaf.wireKey).Nodup := by
    simpa only [leaves, roleLeavesOfForm, List.map_ofFn, Function.comp_def] using
      List.nodup_ofFn.mpr (roleLeafOfForm_marker_injective form wires qubits outputs)
  have separate : List.Disjoint (leaves.map Leaf.inputKey) (leaves.map Leaf.wireKey) := by
    apply List.disjoint_left.mpr
    intro key cell marker
    simp only [leaves, roleLeavesOfForm, List.map_ofFn, List.mem_ofFn] at cell marker
    obtain ⟨first, cellEq⟩ := cell
    obtain ⟨second, markerEq⟩ := marker
    exact roleLeafOfForm_cell_marker_disjoint form wires qubits outputs first second
      (cellEq.trans markerEq.symm)
  have regrouped : ((leaves.map Leaf.inputKey) ++ leaves.map Leaf.wireKey).Perm
      ((leaves.flatMap Leaf.entries).map RuntimeEntry.key) := by
    simpa only [List.map_flatMap, Leaf.entry_keys, List.singleton_append,
      ← List.map_eq_flatMap] using
      List.flatMap_append_perm leaves (fun leaf => [leaf.inputKey]) (fun leaf => [leaf.wireKey])
  exact regrouped.nodup (cells.append markers separate)

variable (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx form.shape)
    (distinct : Function.Injective (fun i => (outputs i).key))

/-- The unselected actual entries remain the frame of the correction. -/
def roleFrameOfForm : RuntimeCtx .quantum :=
  maskFrame (QuantumLayoutView.atomizedContext ctx)
    ((roleLeavesOfForm form wires qubits outputs).flatMap Leaf.entries)

include distinct in
lemma rolePartitionOfForm_covers :
    (partitionEntries (roleLeavesOfForm form wires qubits outputs)
      (roleFrameOfForm form wires qubits outputs)).Perm
      (QuantumLayoutView.atomizedContext ctx).entries :=
  maskFrame_complete_entries _ _ (roleLeavesOfForm_keys_nodup form wires qubits outputs distinct)
    (roleLeavesOfForm_present form wires qubits outputs)

end Forms

/-- Pair the actual binary measurement outcome with its original wire and role. -/
abbrev roleLeaf (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite 2)) : Leaf :=
  roleLeafOfForm .outcome wire qubit output

abbrev roleLeaves (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx (.finite 2)) : List Leaf :=
  roleLeavesOfForm .outcome wires qubits outputs

variable (wires : Fin width ↪ Fin ctx.systemCount)
  (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
  (outputs : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun i => (outputs i).key))

abbrev roleFrame := roleFrameOfForm .outcome wires qubits outputs

include distinct in
lemma rolePartition_covers :
    (partitionEntries (roleLeaves wires qubits outputs) (roleFrame wires qubits outputs)).Perm
      (QuantumLayoutView.atomizedContext ctx).entries :=
  rolePartitionOfForm_covers .outcome wires qubits outputs distinct

/-- One fixed branch per selected original wire, assembled as a parallel tree. -/
def roleTree :=
  treeFromPartition (roleLeaves wires qubits outputs) (roleFrame wires qubits outputs)
    (rolePartition_covers wires qubits outputs distinct)

lemma roleTree_width : (roleTree wires qubits outputs distinct).width = width := by
  rw [roleTree, maskPartition_tree_width]
  simp only [roleLeaves, roleLeavesOfForm, List.length_ofFn]

variable (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)

/-- The complete fixed parallel correction uses the actual cells and wire roles. -/
def roleCorrection {allowAllocation : Bool} :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx allowAllocation :=
  .quantumLayoutView (QuantumLayoutView.atomize ctx)
    (.embed (ContextEmbedding.alongPermutation (rolePartition_covers wires qubits outputs distinct))
      ((roleTree wires qubits outputs distinct).code oracles operations services))

/-- Independent scalar outcomes correct every selected wire in one native layer. -/
lemma roleCorrection_quantumTime_le {allowAllocation : Bool}
    (path : (roleCorrection (allowAllocation := allowAllocation)
      wires qubits outputs distinct oracles operations services).Path) :
    (roleCorrection wires qubits outputs distinct oracles operations services).quantumTime path ≤
      1 :=
  Tree.code_quantumTime_le oracles operations (roleTree wires qubits outputs distinct) services path

/-- All the real selected X events fit the original wire count. -/
lemma roleCorrection_resourcePool {allowAllocation : Bool}
    (path : (roleCorrection (allowAllocation := allowAllocation)
      wires qubits outputs distinct oracles operations services).Path) :
    ∃ selected ≤ width,
      (roleCorrection wires qubits outputs distinct oracles operations services).resourcePool path =
        selected • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model oracles operations services)
          (.gate .singleQubit) := by
  let tree := roleTree wires qubits outputs distinct
  refine ⟨tree.xCount oracles operations services path, ?_, ?_⟩
  · exact (Tree.xCount_le_width oracles operations tree services path).trans_eq
      (roleTree_width wires qubits outputs distinct)
  · exact Tree.code_resourcePool oracles operations tree services path

end

end QuantumAlg.Gate.ClassicalMask
