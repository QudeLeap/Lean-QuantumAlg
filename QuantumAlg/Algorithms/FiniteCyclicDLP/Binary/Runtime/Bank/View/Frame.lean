/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Embedding.Workspace

/-! # Unallocated caller reads lie in the actual complement of both paid banks -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

private lemma bankLocal_storage_key_absent {caller : RuntimeCtx .quantum} {width : Nat}
    (bank : OwnedBank caller) (cells : Cells caller (bankWorkShapes width))
    (distinct : cells.Distinct) {shape : CShape} (read : CStorageRef caller shape)
    (outside : read.key ∉ cells.keys) : read.key ∉ (bankLocalContext bank cells distinct).keys := by
  change read.key ∉ (bankLocalEntries bank cells).map RuntimeEntry.key
  rw [bankLocalEntries, List.map_append, cellEntries_keys]
  intro present
  rcases List.mem_append.mp present with inCells | quantum
  · exact outside inCells
  · have key : read.key = bank.key := List.mem_singleton.mp quantum
    have same := List.inj_on_of_nodup_map caller.keysNodup read.present (slice_present bank) key
    cases same

private lemma bankPair_frame_storage {left right caller : RuntimeCtx .quantum}
    (leftPresent : left.entries ⊆ caller.entries) (rightPresent : right.entries ⊆ caller.entries)
    (apart : List.Disjoint left.keys right.keys) {shape : CShape}
    (ref : CStorageRef caller shape) (leftAside : ref.key ∉ left.keys)
    (rightAside : ref.key ∉ right.keys) :
    ∃ frameRef : CStorageRef (bankPairEmbedding leftPresent rightPresent apart).frame shape,
      (bankPairEmbedding leftPresent rightPresent apart).frameInput (.storage frameRef) =
        .storage ref := by
  let embedding := bankPairEmbedding leftPresent rightPresent apart
  have present : RuntimeEntry.storage ref.key ref.role shape ∈ embedding.frame.entries := by
    change _ ∈ maskFrameEntries caller (left.entries ++ right.entries)
    unfold maskFrameEntries
    apply List.mem_filter.mpr
    refine ⟨ref.present, ?_⟩
    rw [List.map_append, decide_eq_true_eq]
    exact fun included => (List.mem_append.mp included).elim leftAside rightAside
  let original : CStorageRef embedding.frame shape :=
    ⟨ref.key, ref.role, ContextPermutation.slotOfMem present⟩
  refine ⟨original, ?_⟩
  apply congrArg CInputRef.storage
  exact CStorageRef.storageRef_eq_of_key _ _ rfl

variable {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (opened : ExponentView geometry ctx)
    (leftCells rightCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth))
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (firstQubits : ∀ port : Fin opened.first.count,
      (opened.first.layout.wire port).dimension = 2)
    (secondQubits : ∀ port : Fin opened.second.count,
      (opened.second.layout.wire port).dimension = 2)
    (apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
      (bankLocalContext opened.second rightCells rightDistinct).keys)

private lemma phasePair_frame_storage {shape : CShape} (read : CStorageRef opened.viewed shape)
    (leftAside : read.key ∉ leftCells.keys) (rightAside : read.key ∉ rightCells.keys) :
    let placed := placePhaseBanks opened leftCells rightCells leftDistinct rightDistinct
      fits firstQubits secondQubits apart
    ∃ frameRef : CStorageRef placed.embedding.frame shape,
      placed.embedding.frameInput (.storage frameRef) = .storage read := by
  exact bankPair_frame_storage
    (bankLocalEntries_subset opened.first leftCells)
    (bankLocalEntries_subset opened.second rightCells) apart read
    (bankLocal_storage_key_absent opened.first leftCells leftDistinct read leftAside)
    (bankLocal_storage_key_absent opened.second rightCells rightDistinct read rightAside)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
