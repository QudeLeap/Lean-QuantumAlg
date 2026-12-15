/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Readiness
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input.Retained
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame

/-! # The actual scope keeps native readout and control keys away from all supplied reads -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

private def BorrowedRead {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) : Prop :=
  ∃ ref : CStorageRef ctx shape, input = .storage ref ∧ ref.role = .borrowedInput

private lemma BorrowedRead.transport {outer inner : RuntimeCtx .quantum} {shape : CShape}
    {read : CInputRef outer shape} (borrowed : BorrowedRead read)
    (transport : Transport outer inner) : BorrowedRead (transport.liftInput read) := by
  obtain ⟨ref, rfl, role⟩ := borrowed
  exact ⟨transport.liftStorage ref, rfl, (transport.liftStorage_role ref).trans role⟩

private lemma BorrowedRead.measurementCells {ctx : RuntimeCtx .quantum} {shape : CShape}
    (dimension : ℕ+) (count : Nat) {read : CInputRef ctx shape} (borrowed : BorrowedRead read) :
    BorrowedRead (MeasurementCells.liftInput dimension read count) := by
  induction count with
  | zero => exact borrowed
  | succ count ih =>
    obtain ⟨ref, same, role⟩ := ih
    let previous := MeasurementCells.context ctx dimension count
    let key := previous.canonicalFreshKey
    let fresh := previous.canonicalFreshKey_fresh
    change BorrowedRead ((MeasurementCells.liftInput dimension read count).underRetained
      key (.finite dimension) fresh)
    rw [same]
    exact ⟨ref.underRetained key (.finite dimension) fresh, rfl, role⟩

universe v

variable (geometry : Geometry) (G : Type v) [Group G] [Fintype G]

private lemma borrowed_liftThroughReadouts (count : Nat) {shape : CShape}
    {read : CInputRef (bankContext geometry G) shape} (borrowed : BorrowedRead read) :
    BorrowedRead (liftThroughReadouts geometry G count read) := by
  obtain ⟨ref, same, role⟩ := borrowed.measurementCells 2 (measurements geometry count)
  unfold liftThroughReadouts
  rw [same]
  exact ⟨ref.underRetained _ _ _, rfl, role⟩

private lemma readoutInputs_borrowed (count : Nat) :
    BorrowedRead (readoutInputs geometry G count).order ∧
      BorrowedRead (readoutInputs geometry G count).generator ∧
      BorrowedRead (readoutInputs geometry G count).target := by
  refine ⟨borrowed_liftThroughReadouts geometry G count ?_,
    borrowed_liftThroughReadouts geometry G count ?_,
    borrowed_liftThroughReadouts geometry G count ?_⟩ <;> exact ⟨_, rfl, rfl⟩

private lemma sampleCell_awayFrom_bank (count : Nat) (slot : Fin count)
    (bit : Fin (geometry.phaseWidth + geometry.phaseWidth)) {shape : CShape}
    (read : CInputRef (bankContext geometry G) shape) :
    (sampleCell geometry G count slot bit).key ∉
      (liftThroughReadouts geometry G count read).storageKeys := by
  let lifted := MeasurementCells.liftInput 2 read (measurements geometry count)
  have carried := CInputRef.storageKeys_underRetained lifted (scratchKey geometry G count)
    (.finite 2) (scratchFresh geometry G count)
  have known := MeasurementCells.reference_not_mem_liftInput 2 read
    (measurements geometry count) (finProdFinEquiv (slot, bit))
  exact carried.symm ▸ known

section Scope

variable (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum}
    (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
    (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner)

local notation "count" => capacity geometry

private def scopedReadoutCarry : Transport (measured geometry G) inner :=
  (RetainedCells.transport (measured geometry G) (resultShapes geometry)).compose lift

/-- All three actual child operands still have their original borrowed role. -/
lemma scopedInputs_borrowed :
    let current := loadedScope geometry G fits cells distinct lift same extension
    BorrowedRead current.inputs.order ∧ BorrowedRead current.inputs.generator ∧
      BorrowedRead current.inputs.target := by
  let carry := scopedReadoutCarry geometry G lift
  obtain ⟨order, generator, target⟩ := readoutInputs_borrowed geometry G count
  exact ⟨order.transport carry, generator.transport carry, target.transport carry⟩

/-- The actual slot scratch, guard word and retry frame avoid each lifted parent read. -/
lemma scopedRead_controls (separated : cells.TransportSeparated lift)
    {shape : CShape} (read : CInputRef (resultContext geometry G) shape) :
    let current := loadedScope geometry G fits cells distinct lift same extension
    (current.reads.slot.key ∉ (lift.liftInput read).storageKeys ∧
      current.reads.active.key ∉ (lift.liftInput read).storageKeys) ∧
      current.one.key ∉ (lift.liftInput read).storageKeys ∧
      current.trivial.key ∉ (lift.liftInput read).storageKeys ∧
      current.retry.count.key ∉ (lift.liftInput read).storageKeys := by
  let parts := Cells.Partition.split (controlShapes geometry) cells
  let lifted := Cells.Partition.split_transport_separated (controlShapes geometry)
    cells lift separated
  have keys : (parts.1.keys ++ parts.2.keys).Nodup := by
    rw [Cells.Partition.split_keys (controlShapes geometry) cells]
    exact Cells.workspaceCells_distinct_keys_nodup cells distinct
  let avoid (key : StorageKey) (member : key ∈ parts.1.keys) :=
    parts.1.workspaceCells_transportSeparated_avoids_of_mem lift lifted.1 member read
  exact ⟨scopedSelector_disjoint geometry parts.1 parts.2 (List.disjoint_of_nodup_append keys)
      lift lifted.1 read,
    avoid _ (workspaceCells_cellAt_key_mem_keys parts.1 ⟨2, by simp [controlShapes]⟩),
    avoid _ (workspaceCells_cellAt_key_mem_keys parts.1 ⟨3, by simp [controlShapes]⟩),
    parts.2.workspaceCells_transportSeparated_avoids_of_mem lift lifted.2
      (selectedReads_count_key geometry parts.2) read⟩

/-- Every measured cell and reset cell remains outside the original borrowed order read. -/
lemma scopedReadouts_awayFrom_order (slot : Fin count)
    (bit : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    let current := loadedScope geometry G fits cells distinct lift same extension
    current.reset.key ∉ current.inputs.order.storageKeys ∧
      (liftedSampleCell geometry G count (scopedReadoutCarry geometry G lift) slot bit).key ∉
        current.inputs.order.storageKeys := by
  let carry := scopedReadoutCarry geometry G lift
  let order := (bankInputs geometry G).order
  change (carry.liftWrite (resetCell geometry G count)).key ∉
      (carry.liftInput (liftThroughReadouts geometry G count order)).storageKeys ∧ _
  rw [Transport.liftWrite_key, Transport.liftInput_storageKeys]
  refine ⟨CInputRef.fresh_not_mem_storageKeys_underRetained
    (MeasurementCells.liftInput 2 order (measurements geometry count))
    (scratchKey geometry G count) (.finite 2) (scratchFresh geometry G count), ?_⟩
  change (carry.liftWrite (sampleCell geometry G count slot bit)).key ∉
    (carry.liftInput (liftThroughReadouts geometry G count order)).storageKeys
  rw [Transport.liftWrite_key, Transport.liftInput_storageKeys]
  exact sampleCell_awayFrom_bank geometry G count slot bit order

/-- Readout operands, their reset and the borrowed inputs avoid the actual count cell. -/
lemma scopedCount_awayFrom_transported (separated : cells.TransportSeparated lift)
    {shape : CShape} (read : CInputRef (measured geometry G) shape) :
    let current := loadedScope geometry G fits cells distinct lift same extension
    current.retry.count.key ∉
      ((scopedReadoutCarry geometry G lift).liftInput read).storageKeys := by
  let retained := RetainedCells.transport (measured geometry G) (resultShapes geometry)
  have distinctCount := (scopedRead_controls geometry G fits cells distinct lift same extension
    separated (retained.liftInput read)).2.2.2
  exact (Transport.liftInput_compose retained lift read).symm ▸ distinctCount

end Scope

variable {geometry : Geometry} {G : Type v} [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum}

/-- A same-context actual instruction preserves the complete admitted triple. -/
lemma execute_keeps_matched_inputs (inputs : Inputs geometry G ctx)
    (source : KnownOrderProblem G) (sourceGeometry : Geometry.ofProblem source = geometry)
    (code : Circuit (geometry.model G) ctx ctx) (environment : (geometry.model G).Environment)
    (borrowedOrder : BorrowedRead inputs.order)
    (borrowedGenerator : BorrowedRead inputs.generator)
    (borrowedTarget : BorrowedRead inputs.target)
    (noQuantum : ctx.borrowedQuantumWires = [])
    (Reference : Register) {H : Type} [Fintype H]
    (state : State ctx Reference ((geometry.model G).HiddenState × H))
    (admitted : ∀ row, 0 < (state.block row).mass → inputs.Matches row.1 source) :
    ∀ row, 0 < ((code.execute environment Reference state).block row).mass →
      inputs.Matches row.1 source := by
  have inherit {shape : CShape} (input : CInputRef ctx shape) (borrowed : BorrowedRead input)
      (holds : shape.Value → Prop)
      (prior : ∀ row, 0 < (state.block row).mass → holds (row.1.read input)) :
      ∀ row, 0 < ((code.execute environment Reference state).block row).mass →
        holds (row.1.read input) := by
    obtain ⟨ref, rfl, role⟩ := borrowed
    exact execute_keeps_borrowed_read code environment noQuantum ref role holds Reference state
      prior
  intro row live
  exact ⟨sourceGeometry,
    inherit inputs.order borrowedOrder (fun value => value.toNat = source.order)
      (fun row live => (admitted row live).order_eq) row live,
    inherit inputs.generator borrowedGenerator
      (fun value => value = .finite (ClassicalFiniteGroupOracle.encode G source.generator))
      (fun row live => (admitted row live).generator_eq) row live,
    inherit inputs.target borrowedTarget
      (fun value => value = .finite (ClassicalFiniteGroupOracle.encode G source.target))
      (fun row live => (admitted row live).target_eq) row live⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
