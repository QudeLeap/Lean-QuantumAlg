/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Transport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Partition
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index

/-! # One actual canonical circuit with a fixed public geometry and three original inputs -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private abbrev capacity : Nat := retryCapacity geometry.orderWidth

private abbrev measured : RuntimeCtx .quantum :=
  readoutContext geometry G (capacity geometry)

private abbrev resultShapes : List CShape := [.option (.unsignedWord geometry.phaseWidth)]

/-- The formal result is one retained optional logarithm, alongside the existing readouts. -/
public def resultContext : RuntimeCtx .quantum :=
  RetainedCells.context (measured geometry G) (resultShapes geometry)

def resultRef :
    CWriteRef (resultContext geometry G) (.option (.unsignedWord geometry.phaseWidth)) :=
  CWriteRef.retainedHead (measured geometry G) _ _ (measured geometry G).canonicalFreshKey_fresh

private def controlShapes : List CShape :=
  [.unsignedWord (countBits geometry.orderWidth), .bit,
    .unsignedWord (geometry.orderWidth + 1), .bit]

private abbrev retryShapes : List CShape := frameShapes geometry.orderWidth geometry.phaseWidth

private def selectedReads {inner : RuntimeCtx .quantum}
    (control : Cells inner (controlShapes geometry)) (retry : Cells inner (retryShapes geometry))
    (apart : List.Disjoint control.keys retry.keys) :
    RetryReads inner (countBits geometry.orderWidth) := by
  let count := (frameOfCells retry).count
  let slot := (cellAt control ⟨0, by simp [controlShapes]⟩).ref
  let enabled := (cellAt control ⟨1, by simp [controlShapes]⟩).ref
  have countPresent : count.key ∈ retry.keys :=
    workspaceCells_cellAt_key_mem_keys retry ⟨11, by simp [retryShapes, frameShapes]⟩
  have slotPresent : slot.key ∈ control.keys :=
    workspaceCells_cellAt_key_mem_keys control ⟨0, by simp [controlShapes]⟩
  have enabledPresent : enabled.key ∈ control.keys :=
    workspaceCells_cellAt_key_mem_keys control ⟨1, by simp [controlShapes]⟩
  have different (key : StorageKey) (present : key ∈ control.keys) : key ≠ count.key := by
    intro equal
    exact List.disjoint_left.mp apart present (equal.symm ▸ countPresent)
  exact ⟨.storage count.toCStorageRef, slot, enabled,
    by simpa only [CInputRef.storageKeys, List.mem_singleton] using different _ slotPresent,
    by simpa only [CInputRef.storageKeys, List.mem_singleton] using different _ enabledPresent⟩

private lemma result_entries :
    (resultContext geometry G).entries =
      (RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
        readoutPrefix geometry G (capacity geometry)) ++ .ownedLayout ⟨3⟩ geometry.layout ::
          (inputContext geometry G).entries := by
  rw [resultContext, RetainedCells.context_entries, readoutEntries, List.append_assoc]

private structure ScopedRounds (inner : RuntimeCtx .quantum) where
  inputs : Inputs geometry G inner
  preparation : Circuit (geometry.model G) inner inner
  same : geometry.layout.wires = inner.quantumLayout.wires
  qubits : ∀ wire : Fin inner.systemCount, (inner.quantumLayout.wire wire).dimension = 2
  reset : CWriteRef inner (.finite 2)
  retry : Frame inner geometry.orderWidth geometry.phaseWidth
  reads : RetryReads inner (countBits geometry.orderWidth)
  readouts : Fin (capacity geometry) → Fin (geometry.phaseWidth + geometry.phaseWidth) →
    ZReadout inner
  samples : Fin (capacity geometry) → CInputRef inner (sampleShape geometry)
  output : CWriteRef inner (.option (.unsignedWord geometry.phaseWidth))
  one : CWriteRef inner (.unsignedWord (geometry.orderWidth + 1))
  trivial : CWriteRef inner .bit

private def ScopedRounds.body {inner : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G inner) : Circuit (geometry.model G) inner inner :=
  let calibrate := RetryController.into (model := geometry.model G) scope.inputs.order scope.retry
  roundsWithPreparation scope.preparation scope.inputs scope.same scope.qubits scope.reset
    calibrate scope.reads (capacity geometry) scope.readouts scope.samples scope.output

private def ScopedRounds.program {inner : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G inner) : Circuit (geometry.model G) inner inner :=
  orderCase scope.inputs scope.one scope.trivial scope.output (ScopedRounds.body geometry G scope)

private def scopedRoundsAt (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (controlShapes geometry ++
      retryShapes geometry)) (distinct : cells.Distinct)
    (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    ScopedRounds geometry G inner :=
  let fromMeasured := RetainedCells.transport (measured geometry G) (resultShapes geometry)
  let transport := fromMeasured.compose lift
  have retainedWires := RetainedCells.context_quantumWires (measured geometry G)
    (resultShapes geometry)
  have sameLayout : (measured geometry G).quantumLayout.wires = inner.quantumLayout.wires :=
    quantumLayout_wires_of_quantumWires (retainedWires.symm.trans same)
  let inputs := (readoutInputs geometry G (capacity geometry)).lift transport
  let parts := Cells.Partition.split (controlShapes geometry) cells
  have keys : (parts.1.keys ++ parts.2.keys).Nodup := by
    rw [Cells.Partition.split_keys (controlShapes geometry) cells]
    exact Cells.workspaceCells_distinct_keys_nodup cells distinct
  let reads := selectedReads geometry parts.1 parts.2 (List.disjoint_of_nodup_append keys)
  let retry := frameOfCells parts.2
  let output := lift.liftWrite (resultRef geometry G)
  let first := (cellAt parts.1 ⟨2, by simp [controlShapes]⟩).ref
  let trivial := (cellAt parts.1 ⟨3, by simp [controlShapes]⟩).ref
  let retainedPrefix : List (RuntimeEntry .quantum) :=
    RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
      readoutPrefix geometry G (capacity geometry)
  let workspace : List (RuntimeEntry .quantum) := extension.cells.map (fun cell =>
    RuntimeEntry.storage cell.1 .workspace cell.2)
  let original := (inputContext geometry G).entries
  let prep := prepareOwned geometry G (workspace ++ retainedPrefix) original ⟨3⟩
    (extension.preservesEntry retainedPrefix original _ (result_entries geometry G))
    inputs.order fits
  { inputs := inputs
    preparation := prep
    same := (readoutWires geometry G (capacity geometry)).trans sameLayout
    qubits := liftQubits sameLayout (readoutQubits geometry G (capacity geometry))
    reset := transport.liftWrite (resetCell geometry G (capacity geometry))
    retry := retry
    reads := reads
    readouts := fun slot bit => liftReadout transport sameLayout
      (measureSample geometry G (capacity geometry) slot bit)
    samples := fun slot => transport.liftInput (sampleRead geometry G (capacity geometry) slot)
    output := output
    one := first
    trivial := trivial }

private def scopedBodyAt (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (controlShapes geometry ++
      retryShapes geometry)) (distinct : cells.Distinct)
    (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    Circuit (geometry.model G) inner inner :=
  ScopedRounds.program geometry G
    (scopedRoundsAt geometry G fits cells distinct lift same extension)

private def scopedBody (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    Circuit (geometry.model G) (resultContext geometry G) (resultContext geometry G) :=
  withCellsWithQuantumWires (model := geometry.model G) (resultContext geometry G)
    (controlShapes geometry ++ retryShapes geometry)
    fun cells distinct lift _ same extension =>
      scopedBodyAt geometry G fits cells distinct lift same extension

/-- No source order, generator, or target is captured in the fixed program. -/
def canonicalCircuit (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    Circuit (geometry.model G) (inputContext geometry G) (resultContext geometry G) :=
  (prepareBank geometry G).seq
    ((allocateReadouts geometry G (capacity geometry)).seq
      ((RetainedCells.allocate (model := geometry.model G) (measured geometry G)
        (resultShapes geometry)).seq
        (scopedBody geometry G fits)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
