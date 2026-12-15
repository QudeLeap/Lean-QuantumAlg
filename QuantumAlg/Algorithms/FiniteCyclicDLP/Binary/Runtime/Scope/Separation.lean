/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope

/-! # The actual retry cells, sample cells and reset scratch stay disjoint in scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

universe u

variable (geometry : Geometry) {G : Type u} [Group G] [Fintype G]

private lemma selectedReads_count_ref {ctx : RuntimeCtx .quantum}
    (control : Cells ctx (controlShapes geometry)) (frame : Cells ctx (retryShapes geometry))
    (apart : List.Disjoint control.keys frame.keys) :
    (selectedReads geometry control frame apart).count =
      .storage (frameOfCells frame).count.toCStorageRef := rfl

private lemma selectedReads_slot_key {ctx : RuntimeCtx .quantum}
    (control : Cells ctx (controlShapes geometry)) (frame : Cells ctx (retryShapes geometry))
    (apart : List.Disjoint control.keys frame.keys) :
    (selectedReads geometry control frame apart).slot.key ∈ control.keys :=
  workspaceCells_cellAt_key_mem_keys control ⟨0, by simp [controlShapes]⟩

private lemma selectedReads_active_key {ctx : RuntimeCtx .quantum}
    (control : Cells ctx (controlShapes geometry)) (frame : Cells ctx (retryShapes geometry))
    (apart : List.Disjoint control.keys frame.keys) :
    (selectedReads geometry control frame apart).active.key ∈ control.keys :=
  workspaceCells_cellAt_key_mem_keys control ⟨1, by simp [controlShapes]⟩

private lemma selectedReads_count_key {ctx : RuntimeCtx .quantum}
    (frame : Cells ctx (retryShapes geometry)) :
    (frameOfCells frame).count.key ∈ frame.keys :=
  workspaceCells_cellAt_key_mem_keys frame ⟨11, by simp [retryShapes, frameShapes]⟩

private lemma nativeSample_reset_disjoint (count : Nat) (slot : Fin count) :
    (resetCell geometry G count).key ∉ (sampleRead geometry G count slot).storageKeys := by
  let before := samplesContext geometry G count
  let reset := scratchKey geometry G count
  let vector : CInputRef before (.fixedVector (geometry.phaseWidth + geometry.phaseWidth)
    (.finite 2)) :=
    .fixedVector fun bit => .storage
      (MeasurementCells.reference (bankContext geometry G) 2 (measurements geometry count)
        (finProdFinEquiv (slot, bit))).toCStorageRef
  have distinct := CInputRef.fresh_not_mem_storageKeys_underRetained vector reset (.finite 2)
    (scratchFresh geometry G count)
  exact distinct

/-- The concrete transport keeps the reset scratch outside every measured input vector. -/
lemma liftedSample_reset_disjoint (count : Nat) {inner : RuntimeCtx .quantum}
    (transport : Transport (readoutContext geometry G count) inner) (slot : Fin count) :
    (transport.liftWrite (resetCell geometry G count)).key ∉
      (transport.liftInput (sampleRead geometry G count slot)).storageKeys := by
  rw [transport.liftWrite_key, transport.liftInput_storageKeys]
  exact nativeSample_reset_disjoint geometry (G := G) count slot

/-- The retained measured words are still outside both actual selection destinations. -/
lemma scopedSelector_disjoint {outer inner : RuntimeCtx .quantum}
    (control : Cells inner (controlShapes geometry)) (frame : Cells inner (retryShapes geometry))
    (apart : List.Disjoint control.keys frame.keys) (transport : Transport outer inner)
    (separated : control.TransportSeparated transport) {shape : CShape}
    (read : CInputRef outer shape) :
    let reads := selectedReads geometry control frame apart
    reads.slot.key ∉ (transport.liftInput read).storageKeys ∧
      reads.active.key ∉ (transport.liftInput read).storageKeys :=
  ⟨control.workspaceCells_transportSeparated_avoids_of_mem transport separated
      (selectedReads_slot_key geometry control frame apart) read,
    control.workspaceCells_transportSeparated_avoids_of_mem transport separated
      (selectedReads_active_key geometry control frame apart) read⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
