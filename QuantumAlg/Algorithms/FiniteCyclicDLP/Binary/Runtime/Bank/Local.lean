/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Cells
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Partition

/-! # The actual paid preparation child uses one real owned slice and its private lexical cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

variable {caller : RuntimeCtx .quantum} {shapes : List CShape}

/-- Project the exact existing workspace entries of one typed cell package. -/
private def cellEntries : {shapes : List CShape} → Cells caller shapes →
    List (RuntimeEntry .quantum)
  | [], .nil => []
  | shape :: _, .cons head tail =>
      .storage head.ref.key .workspace shape :: cellEntries tail

private lemma cellEntries_keys (cells : Cells caller shapes) :
    (cellEntries cells).map RuntimeEntry.key = cells.keys := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    change head.ref.key :: (cellEntries tail).map RuntimeEntry.key = head.ref.key :: tail.keys
    rw [ih]

private lemma cellEntries_wires (cells : Cells caller shapes) :
    (cellEntries cells).flatMap RuntimeEntry.quantumWires = [] := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    change (cellEntries tail).flatMap RuntimeEntry.quantumWires = []
    exact ih

private lemma cellEntries_subset (cells : Cells caller shapes) :
    cellEntries cells ⊆ caller.entries := by
  induction cells with
  | nil => exact List.nil_subset _
  | cons head tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with same | inTail
    · subst entry
      simpa only [head.role] using head.ref.toCStorageRef.present
    · exact ih inTail

private lemma slice_present (bank : OwnedBank caller) :
    RuntimeEntry.ownedLayout bank.key bank.layout ∈ caller.entries := by
  rw [bank.entries]
  exact List.mem_append_right _ (List.mem_cons_self ..)

variable (bank : OwnedBank caller) (cells : Cells caller shapes)

private lemma cellEntries_storage (cells : Cells caller shapes)
    (entry : RuntimeEntry .quantum) (member : entry ∈ cellEntries cells) :
    ∃ key shape, entry = .storage key .workspace shape := by
  induction cells with
  | nil => exact (List.not_mem_nil member).elim
  | @cons shape shapes first rest ih =>
    rcases List.mem_cons.mp member with here | there
    · exact ⟨first.ref.key, shape, here⟩
    · exact ih there

private lemma sliceKey_absent : bank.key ∉ cells.keys := by
  intro found
  rw [← cellEntries_keys cells] at found
  obtain ⟨entry, member, key⟩ := List.mem_map.mp found
  have same := List.inj_on_of_nodup_map caller.keysNodup
    (cellEntries_subset cells member) (slice_present bank) key
  obtain ⟨_, _, shape⟩ := cellEntries_storage cells entry member
  rw [shape] at same
  contradiction

/-- The full actual local entry list of one child, without spectator data. -/
def bankLocalEntries : List (RuntimeEntry .quantum) :=
  cellEntries cells ++ [.ownedLayout bank.key bank.layout]

lemma bankLocalEntries_subset : bankLocalEntries bank cells ⊆ caller.entries := by
  intro entry present
  rcases List.mem_append.mp present with inCells | inBank
  · exact cellEntries_subset cells inCells
  · have same := List.mem_singleton.mp inBank
    exact same ▸ slice_present bank

/-- The actual child context has one original owned slice and exactly its own paid storage. -/
def bankLocalContext (distinct : cells.Distinct) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (bankLocalEntries bank cells)
    (by
      rw [bankLocalEntries, List.map_append, cellEntries_keys]
      exact (Cells.workspaceCells_distinct_keys_nodup cells distinct).append
        (List.nodup_singleton _)
        (List.disjoint_left.mpr (by
          intro key present selected
          have same : key = bank.key := List.mem_singleton.mp selected
          exact sliceKey_absent bank cells (same ▸ present))))
    (by
      rw [bankLocalEntries, List.flatMap_append, cellEntries_wires, List.nil_append]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        RuntimeEntry.quantumWires, QuantumLayout.identities, QuantumLayout.wires,
        List.map_ofFn, Function.comp_def] using bank.layout.identities_nodup)

lemma bankLocalKeys (distinct : cells.Distinct) :
    (bankLocalContext bank cells distinct).keys = cells.keys ++ [bank.key] := by
  change (bankLocalEntries bank cells).map RuntimeEntry.key = _
  rw [bankLocalEntries, List.map_append, cellEntries_keys]
  rfl

/-- Disjoint workspace packages and distinct physical slice keys give the actual local split. -/
lemma bankLocalKeys_disjoint
    (first second : OwnedBank caller) {leftShapes rightShapes : List CShape}
    (leftCells : Cells caller leftShapes) (rightCells : Cells caller rightShapes)
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)
    (keyDistinct : first.key ≠ second.key)
    (cellsSeparate : List.Disjoint leftCells.keys rightCells.keys) :
    List.Disjoint (bankLocalContext first leftCells leftDistinct).keys
      (bankLocalContext second rightCells rightDistinct).keys := by
  rw [bankLocalKeys, bankLocalKeys]
  apply List.disjoint_left.mpr
  intro key inLeft inRight
  rcases List.mem_append.mp inLeft with leftCell | leftKey
  · rcases List.mem_append.mp inRight with rightCell | rightKey
    · exact List.disjoint_left.mp cellsSeparate leftCell rightCell
    · exact sliceKey_absent second leftCells ((List.mem_singleton.mp rightKey) ▸ leftCell)
  · rcases List.mem_append.mp inRight with rightCell | rightKey
    · exact sliceKey_absent first rightCells ((List.mem_singleton.mp leftKey) ▸ rightCell)
    · exact keyDistinct ((List.mem_singleton.mp leftKey).symm.trans
        (List.mem_singleton.mp rightKey))

private def relocateCells {localCtx : RuntimeCtx .quantum} :
    {shapes : List CShape} → (cells : Cells caller shapes) →
      cellEntries cells ⊆ localCtx.entries → Cells localCtx shapes
  | [], .nil, _ => .nil
  | shape :: _, .cons head tail, present =>
      let headMem : RuntimeEntry.storage head.ref.key .workspace shape ∈ localCtx.entries :=
        present List.mem_cons_self
      let ref : CWriteRef localCtx shape :=
        { toCStorageRef := ⟨head.ref.key, .workspace, ContextPermutation.slotOfMem headMem⟩
          writable := by decide }
      Cells.cons ⟨ref, rfl⟩
        (relocateCells tail (fun _ member => present (List.mem_cons_of_mem _ member)))

private lemma relocateCells_keys {localCtx : RuntimeCtx .quantum} (cells : Cells caller shapes)
    (present : cellEntries cells ⊆ localCtx.entries) :
    (relocateCells cells present).keys = cells.keys := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    change head.ref.key :: (relocateCells tail _).keys = head.ref.key :: tail.keys
    exact congrArg (List.cons head.ref.key) (ih _)

/-- Recover exactly the pre-existing cells and physical positions inside this placed child. -/
def bankInLocalContext {width : Nat} (cells : Cells caller (bankWorkShapes width))
    (distinct : cells.Distinct) (fits : width + 1 ≤ bank.count)
    (qubits : ∀ wire : Fin bank.count, (bank.layout.wire wire).dimension = 2) :
    Bank (bankLocalContext bank cells distinct) width :=
  let localBank : OwnedBank (bankLocalContext bank cells distinct) :=
    ⟨cellEntries cells, [], bank.key, bank.count, bank.layout, rfl⟩
  let subset : cellEntries cells ⊆ (bankLocalContext bank cells distinct).entries :=
    fun _ member => List.mem_append_left _ member
  let localCells := relocateCells cells subset
  have localDistinct : localCells.Distinct := by
    apply (Cells.Partition.distinct_iff _).mpr
    exact (relocateCells_keys cells subset).symm ▸
      Cells.workspaceCells_distinct_keys_nodup cells distinct
  bankFromCells (littleEndianOwnedTarget localBank fits qubits) localCells localDistinct

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
