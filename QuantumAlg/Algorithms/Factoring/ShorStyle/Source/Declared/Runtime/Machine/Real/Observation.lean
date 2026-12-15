/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# Actual capacity-width phase readout for a stored Shor draw

The exact stored sampler and fixed declared query operate in the caller bank.
Every phase wire writes its own retained finite result. One paid packing
instruction produces the phase bits used by the runtime recovery program.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution

noncomputable section

variable (ctx : RuntimeCtx .quantum) (width : Nat)

/-- Allocate the one packed result without changing the complete quantum bank. -/
abbrev packedContext : RuntimeCtx .quantum :=
  ctx.addRetained ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh

/-- Every individual finite outcome is retained on the actual measured path. -/
abbrev post : RuntimeCtx .quantum := MeasurementCells.context (packedContext ctx width) 2
  (2 * width)

def phaseRef : CWriteRef (post ctx width) (.bits (2 * width)) :=
  MeasurementCells.liftWrite 2
    (CWriteRef.retainedHead ctx ctx.canonicalFreshKey (.bits (2 * width))
      ctx.canonicalFreshKey_fresh) (2 * width)

/-- Preserve a structural read through the actual phase-result and measurement cells. -/
def liftInput {shape : CShape} (input : CInputRef ctx shape) : CInputRef (post ctx width) shape :=
  MeasurementCells.liftInput 2
    (input.underRetained ctx.canonicalFreshKey (.bits (2 * width))
      ctx.canonicalFreshKey_fresh) (2 * width)

/-- Preserve a caller destination beneath the actual finite readout cells. -/
def liftWrite {shape : CShape} (output : CWriteRef ctx shape) :
    CWriteRef (post ctx width) shape :=
  MeasurementCells.liftWrite 2
    (output.underRetained ctx.canonicalFreshKey (.bits (2 * width))
      ctx.canonicalFreshKey_fresh) (2 * width)

/-- Both result allocations have precisely the original ordered bank wires. -/
lemma post_quantumWires : (post ctx width).quantumWires = ctx.quantumWires :=
  MeasurementCells.context_quantumWires (packedContext ctx width) 2 (2 * width)

variable (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

include wires in
private lemma post_layout_wires :
    (CapacityQuery.layout width).wires = (post ctx width).quantumLayout.wires :=
  wires.trans (ctx.quantumLayout_wires.trans
    ((post_quantumWires ctx width).symm.trans (post ctx width).quantumLayout_wires.symm))

private def phasePosition (index : Fin (2 * width)) : Fin (2 * width + width) :=
  ⟨index.val, index.isLt.trans_le (Nat.le_add_right _ _)⟩

private abbrev phaseWire (index : Fin (2 * width)) : Fin (post ctx width).systemCount :=
  positionsOfEqualWires (CapacityQuery.layout width) (post ctx width).quantumLayout
    (post_layout_wires ctx width wires) (phasePosition width index)

private lemma readoutDimension (index : Fin (2 * width)) :
    ((post ctx width).quantumLayout.wire (phaseWire ctx width wires index)).dimension = 2 := by
  exact congrArg QuantumWire.dimension (wireAtCorrespondingPosition _ _ _
    (phasePosition width index))

/-- One actual phase-prefix wire writes its matching original finite cell. -/
def readout (index : Fin (2 * width)) : ZReadout (post ctx width) where
  wire := phaseWire ctx width wires index
  output := Eq.mpr (congrArg (fun dimension => CWriteRef (post ctx width) (.finite dimension))
    (readoutDimension ctx width wires index))
      (MeasurementCells.reference (packedContext ctx width) 2 (2 * width) index)

/-- Actual finite readouts occur in the same phase order as the declared sampling source. -/
def readouts : List (ZReadout (post ctx width)) := List.ofFn (readout ctx width wires)

/-- Read and pack exactly the cells written by the physical measurement sequence. -/
def pack : ClassicalOp (.fixedVector (2 * width) (.finite 2))
    (.bits (2 * width)) (post ctx width) (post ctx width) :=
  .packFiniteBits (2 * width) (post ctx width)
    (MeasurementCells.input (packedContext ctx width) 2 (2 * width)) (phaseRef ctx width)

/-- Allocate the actual packed result and all real finite outcome cells. -/
def allocate : Circuit (CapacityQuery.model width) ctx (post ctx width) :=
  .seq (.retain (model := CapacityQuery.model width) ctx ctx.canonicalFreshKey
      (.bits (2 * width)) ctx.canonicalFreshKey_fresh)
    (MeasurementCells.allocate (model := CapacityQuery.model width)
      (packedContext ctx width) 2 (2 * width))

/-- Terminal measurement and packing consume the quantum output of the stored query. -/
def readoutCode : Circuit (CapacityQuery.model width) (post ctx width) (post ctx width) :=
  .seq (Circuit.measurementSequence (gates := AlgorithmGate.model)
      (oracles := DeclaredSource.model width (2 * width))
      (operations := BitWord.model) (classicalOracles := .empty) (readouts ctx width wires))
    (BitWord.instruction (execution := CapacityQuery.model width) (pack ctx width))

/-- The actual lifted base selects the original member within the full readout context. -/
def queryCode (parameter : CInputRef ctx (ParameterShape width)) :
    Circuit (CapacityQuery.model width) (post ctx width) (post ctx width) :=
  CapacityQuery.code (post_layout_wires ctx width wires)
    (.first (liftInput ctx width parameter))

/-- One lowered selected member, its finite measurements and the actual packed phase result. -/
def memberReadout (parameter : CInputRef ctx (ParameterShape width)) :
    Circuit (CapacityQuery.model width) (post ctx width) (post ctx width) :=
  .seq (queryCode ctx width wires parameter) (readoutCode ctx width wires)

/-- The actual stored-input sampler, declared query, finite measurements and packed record. -/
def code (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) :
    Circuit (CapacityQuery.model width) ctx (post ctx width) :=
  .seq (Sampler.Capacity.draw modulus sample parameter)
    (.seq (allocate ctx width) (memberReadout ctx width wires (.storage parameter.toCStorageRef)))

/-- The actual phase result, alongside the complete retained live-storage listing. -/
def run (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) :
    AlgorithmRun (CapacityQuery.model width) ctx (post ctx width) (.bits (2 * width)) where
  code := code ctx width wires modulus sample parameter
  output := Output.all (post ctx width) (.read (.storage (phaseRef ctx width).toCStorageRef))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
