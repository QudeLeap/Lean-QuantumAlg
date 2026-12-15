/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reference
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.ReadoutKeys
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Readout
import all QuantumAlg.Core.Execution.Measurement.Readout
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # The actual named readout cells decode exactly the original physical exponent coordinates -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

section Physical

variable {ctx : RuntimeCtx .quantum} (geometry : Geometry)

local notation "width" => (Geometry.phaseWidth geometry + Geometry.phaseWidth geometry)

private def originalExponentPosition
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (index : Fin width) : Fin ctx.systemCount :=
  positionsOfEqualWires geometry.layout ctx.quantumLayout same
    (Fin.castAdd geometry.orderWidth index)

private lemma originalExponentQubit
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (index : Fin width) :
    (ctx.quantumLayout.wire (originalExponentPosition geometry same index)).dimension = 2 :=
  (congrArg QuantumWire.dimension
    (wireAtCorrespondingPosition geometry.layout ctx.quantumLayout same
      (Fin.castAdd geometry.orderWidth index))).trans (geometryQubit geometry _)

private def nativeReadout (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (cells : Fin (geometry.phaseWidth + geometry.phaseWidth) → CWriteRef ctx (.finite 2))
    (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) : ZReadout ctx :=
  QubitReadouts.readout (originalExponentPosition geometry same index)
    (originalExponentQubit geometry same index) (cells index)

private def nativeSample
    (cells : Fin (geometry.phaseWidth + geometry.phaseWidth) → CWriteRef ctx (.finite 2)) :
    CInputRef ctx (.fixedVector (geometry.phaseWidth + geometry.phaseWidth) (.finite 2)) :=
  QubitReadouts.input cells

end Physical

universe u

private def nativeMeasurementOutcome (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum} (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (cells : Fin (geometry.phaseWidth + geometry.phaseWidth) → CWriteRef ctx (.finite 2))
    (store : Store ctx) (basis : ctx.register.Index) :
    TerminalZMeasure.Outcome (geometry.phaseWidth + geometry.phaseWidth) :=
  let readouts := List.ofFn (nativeReadout geometry same cells)
  let recorded := actualMeasuredStore (geometry := geometry) (G := G) readouts store basis
  let refs := nativeSample geometry cells
  fun bit => decide (((recorded.read refs).get bit).toFin.val = 1)

section Numeric

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum} (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (cells : Fin (geometry.phaseWidth + geometry.phaseWidth) → CWriteRef ctx (.finite 2))

private lemma nativeMeasurementOutcome_read
    (distinct : Function.Injective (fun index => (cells index).key))
    (store : Store ctx) (basis : ctx.register.Index)
    (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    nativeMeasurementOutcome geometry G same cells store basis index =
      decide ((basis (originalExponentPosition geometry same index)).val = 1) := by
  exact QubitReadouts.written_mask (allowAllocation := true)
    (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (services := ClassicalFiniteGroupOracle.model G) (originalExponentPosition geometry same)
    (originalExponentQubit geometry same) cells distinct store basis index

end Numeric

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum}
    (same : (Geometry.ofProblem source).layout.wires = ctx.quantumLayout.wires)
    (cells : Fin (OrderPreparation.width source + OrderPreparation.width source) →
      CWriteRef ctx (.finite 2))

/-- The actual retained measurement word has the original source outcome in every basis fiber. -/
lemma paid_readout_original_at (distinct : Function.Injective (fun index => (cells index).key))
    (store : Store ctx) (basis : ctx.register.Index)
    (index : Fin (OrderPreparation.width source + OrderPreparation.width source)) :
    nativeMeasurementOutcome (Geometry.ofProblem source) G same cells store basis index =
      Binary.readout source
        ((basisOfEqualWires (Geometry.ofProblem source).layout ctx.quantumLayout same).symm
          basis) index := by
  let geom := Geometry.ofProblem source
  let coordinates := basisOfEqualWires geom.layout ctx.quantumLayout same
  have read := basisOfEqualWires_value geom.layout ctx.quantumLayout same
    (coordinates.symm basis) (Fin.castAdd geom.orderWidth index)
  have followed : (coordinates (coordinates.symm basis)
      (positionsOfEqualWires geom.layout ctx.quantumLayout same
        (Fin.castAdd geom.orderWidth index))).val =
      (basis (originalExponentPosition geom same index)).val :=
    congrArg (fun row => (row (originalExponentPosition geom same index)).val)
      (coordinates.apply_symm_apply basis)
  refine (nativeMeasurementOutcome_read geom G same cells distinct store basis index).trans ?_
  have originally := Binary.binaryDLP_readout_apply source (coordinates.symm basis) index
  exact (congrArg (fun value : Nat => decide (value = 1))
    (followed.symm.trans read)).trans originally.symm

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
