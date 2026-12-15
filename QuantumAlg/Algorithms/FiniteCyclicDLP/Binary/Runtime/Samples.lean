/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs
import all QuantumAlg.Core.Execution.Measurement.Cells.Bank
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # Real chronological readout cells on the original physical exponent wires -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G] (capacity : Nat)

private abbrev phaseCells : Nat := geometry.phaseWidth + geometry.phaseWidth

private abbrev measurements : Nat := capacity * phaseCells geometry

private abbrev samplesContext : RuntimeCtx .quantum :=
  MeasurementCells.context (bankContext geometry G) 2 (measurements geometry capacity)

private def scratchKey : StorageKey := (samplesContext geometry G capacity).canonicalFreshKey

private lemma scratchFresh :
    scratchKey geometry G capacity ∉ (samplesContext geometry G capacity).keys :=
  RuntimeCtx.runtimeCtx_canonicalFreshKey_fresh _

/-- Every sample bit stays in its indexed retained cell. Reset reuses one separate bit. -/
def readoutContext : RuntimeCtx .quantum :=
  (samplesContext geometry G capacity).addRetained (scratchKey geometry G capacity) (.finite 2)
    (scratchFresh geometry G capacity)

/-- The actual cursor reset and sample slots precede the original bank entry. -/
def readoutPrefix : List (RuntimeEntry .quantum) :=
  .storage (scratchKey geometry G capacity) .retained (.finite 2) ::
    MeasurementCells.retainedEntries (bankContext geometry G) 2 (measurements geometry capacity)

lemma readoutEntries :
    (readoutContext geometry G capacity).entries =
      readoutPrefix geometry G capacity ++ .ownedLayout ⟨3⟩ geometry.layout ::
        (inputContext geometry G).entries := by
  change .storage (scratchKey geometry G capacity) .retained (.finite 2) ::
    (samplesContext geometry G capacity).entries = _
  rw [MeasurementCells.context_entries]
  rfl

/-- Physically retain all sample cells in the same order as the previous reusable sampler. -/
def allocateReadouts : Circuit (geometry.model G) (bankContext geometry G)
    (readoutContext geometry G capacity) :=
  (MeasurementCells.allocate (model := geometry.model G) (bankContext geometry G) 2
    (measurements geometry capacity)).seq
    (Circuit.retain (model := geometry.model G) (samplesContext geometry G capacity)
      (scratchKey geometry G capacity) (.finite 2) (scratchFresh geometry G capacity))

def resetCell : CWriteRef (readoutContext geometry G capacity) (.finite 2) :=
  CWriteRef.retainedHead (samplesContext geometry G capacity) (scratchKey geometry G capacity)
    (.finite 2) (scratchFresh geometry G capacity)

private def sampleCell (slot : Fin capacity) (bit : Fin (phaseCells geometry)) :
    CWriteRef (readoutContext geometry G capacity) (.finite 2) :=
  (MeasurementCells.reference (bankContext geometry G) 2 (measurements geometry capacity)
    (finProdFinEquiv (slot, bit))).underRetained (scratchKey geometry G capacity) (.finite 2)
      (scratchFresh geometry G capacity)

/-- The true measured sample is assembled from its actual retained slots. -/
def sampleRead (slot : Fin capacity) :
    CInputRef (readoutContext geometry G capacity)
      (.fixedVector (phaseCells geometry) (.finite 2)) :=
  .fixedVector fun bit => .storage (sampleCell geometry G capacity slot bit).toCStorageRef

lemma readoutWires : geometry.layout.wires =
    (readoutContext geometry G capacity).quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires]
  change geometry.layout.wires = (samplesContext geometry G capacity).quantumWires
  rw [MeasurementCells.context_quantumWires, ← RuntimeCtx.quantumLayout_wires]
  exact bankWires geometry G

private def readoutPosition (bit : Fin (phaseCells geometry)) :
    Fin (readoutContext geometry G capacity).systemCount :=
  positionsOfEqualWires geometry.layout (readoutContext geometry G capacity).quantumLayout
    (readoutWires geometry G capacity) (Fin.castAdd geometry.orderWidth bit)

private lemma geometryQubit (wire : Fin geometry.qubitCount) :
    (geometry.layout.wire wire).dimension = 2 := by
  refine Fin.addCases (fun index => ?_) (fun index => ?_) wire
  · simp only [Geometry.layout, QuantumLayout.append, Fin.append_left]
    rfl
  · simp only [Geometry.layout, QuantumLayout.append, Fin.append_right]
    rfl

lemma readoutQubits (wire : Fin (readoutContext geometry G capacity).systemCount) :
    ((readoutContext geometry G capacity).quantumLayout.wire wire).dimension = 2 := by
  let wires := positionsOfEqualWires geometry.layout
    (readoutContext geometry G capacity).quantumLayout (readoutWires geometry G capacity)
  have same := wireAtCorrespondingPosition geometry.layout
    (readoutContext geometry G capacity).quantumLayout (readoutWires geometry G capacity)
    (wires.symm wire)
  change ((readoutContext geometry G capacity).quantumLayout.wire (wires (wires.symm
    wire))) = _ at same
  rw [Equiv.apply_symm_apply] at same
  rw [same]
  exact geometryQubit geometry _

/-- Measurement and recovery use the same typed sample cells at the original physical positions. -/
def measureSample (slot : Fin capacity) (bit : Fin (phaseCells geometry)) :
    ZReadout (readoutContext geometry G capacity) :=
  QubitReadouts.readout (readoutPosition geometry G capacity bit)
    (readoutQubits geometry G capacity _) (sampleCell geometry G capacity slot bit)

private def liftThroughReadouts {shape : CShape}
    (input : CInputRef (bankContext geometry G) shape) :
    CInputRef (readoutContext geometry G capacity) shape :=
  (MeasurementCells.liftInput 2 input (measurements geometry capacity)).underRetained
    (scratchKey geometry G capacity) (.finite 2) (scratchFresh geometry G capacity)

/-- All three borrowed values survive through the measured batch's own allocation. -/
def readoutInputs : Inputs geometry G (readoutContext geometry G capacity) :=
  let inputs := bankInputs geometry G
  ⟨liftThroughReadouts geometry G capacity inputs.order,
    liftThroughReadouts geometry G capacity inputs.generator,
    liftThroughReadouts geometry G capacity inputs.target⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
