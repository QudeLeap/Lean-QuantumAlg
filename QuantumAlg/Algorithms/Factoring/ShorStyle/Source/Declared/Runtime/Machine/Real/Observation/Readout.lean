/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query.Basis
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Core.Execution.Measurement.Readout
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Core.Execution.FiniteReadout

/-!
# Physical phase readout and paid packing at public capacity

The actual retained cells and complete measurement path yield the original
phase bits. Every earlier structural read and Reference matrix coordinate
survives, so recovery consumes the word produced by the measured query.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private abbrev measured : Circuit (CapacityQuery.model width) (post ctx width) (post ctx width) :=
  Circuit.measurementSequence (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) (readouts ctx width wires)

/-- The chronological sequence uses exactly the finite physical phase labels. -/
abbrev basisPath (basis : (post ctx width).register.Index) : (measured ctx width wires).Path :=
  Circuit.measurementBasisPath (allowAllocation := true) (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) (readouts ctx width wires) basis

/-- The actual measurement sequence writes each outcome to its true retained cell. -/
abbrev measuredStore (store : Store (post ctx width)) (basis : (post ctx width).register.Index) :
    Store (post ctx width) :=
  Circuit.writeMeasurementPath (allowAllocation := true) (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) (readouts ctx width wires) store (basisPath ctx width wires basis)

/-- The real phase-bit pack consumes the actual store after the finite outcomes. -/
def packedStore (store : Store (post ctx width)) (basis : (post ctx width).register.Index) :
    Store (post ctx width) :=
  (measuredStore ctx width wires store basis).applyOp (pack ctx width)

private lemma readout_key (index : Fin (2 * width)) :
    (readout ctx width wires index).output.key =
      (MeasurementCells.reference (packedContext ctx width) 2 (2 * width) index).key :=
  FiniteReadout.transported_key (readoutDimension ctx width wires index) _

private lemma measured_cell (store : Store (post ctx width))
    (basis : (post ctx width).register.Index) (index : Fin (2 * width)) :
    ((measuredStore ctx width wires store basis).read
        (.storage (MeasurementCells.reference (packedContext ctx width) 2
          (2 * width) index).toCStorageRef)).toFin.val =
      (basis (readout ctx width wires index).wire).val := by
  have nodup : ((readouts ctx width wires).map fun item => item.output.key).Nodup := by
    rw [readouts, List.map_ofFn]
    apply List.nodup_ofFn.mpr
    intro left right same
    have keys := (readout_key ctx width wires left).symm.trans
      (same.trans (readout_key ctx width wires right))
    exact MeasurementCells.reference_key_injective _ _ _ keys
  have actual := Circuit.writeMeasurementBasis_read (allowAllocation := true)
    (gates := AlgorithmGate.model) (oracles := DeclaredSource.model width (2 * width))
    (operations := BitWord.model) (services := ClassicalOracleModel.empty)
    (readouts ctx width wires) nodup (readout ctx width wires index)
    (List.mem_ofFn.mpr ⟨index, rfl⟩) store basis
  have numeric := congrArg (fun value => value.toFin.val) actual
  have transported : ((measuredStore ctx width wires store basis).read
      (.storage (readout ctx width wires index).output.toCStorageRef)).toFin.val =
      ((measuredStore ctx width wires store basis).read
        (.storage (MeasurementCells.reference (packedContext ctx width) 2
          (2 * width) index).toCStorageRef)).toFin.val :=
    FiniteReadout.transported_read_value (readoutDimension ctx width wires index) _
      (measuredStore ctx width wires store basis)
  exact transported.symm.trans numeric

/-- The actual retained phase word is indexed by its own physical measurement bits. -/
lemma packed_output (store : Store (post ctx width)) (basis : (post ctx width).register.Index) :
    (packedStore ctx width wires store basis).read (FirstAccepted.cellRead (phaseRef ctx width)) =
      .bits (fun index => decide ((basis (readout ctx width wires index).wire).val = 1)) := by
  refine (Store.read_applyOp_output _ (pack ctx width)).trans ?_
  change CShape.Value.bits (fun index => decide
    (((measuredStore ctx width wires store basis).read
        (.storage (MeasurementCells.reference (packedContext ctx width) 2
          (2 * width) index).toCStorageRef)).toFin.val = 1)) = _
  apply congrArg CShape.Value.bits
  funext index
  rw [measured_cell ctx width wires]

/-- Actual phase bits are the canonical readout of the same complete source basis label. -/
lemma packed_source (store : Store (post ctx width)) (basis : (post ctx width).register.Index) :
    (packedStore ctx width wires store basis).read (FirstAccepted.cellRead (phaseRef ctx width)) =
      .bits ((OrderFinding.Native.measurement (2 * width) width).readout
        (CapacityQuery.binaryIndex (post_layout_wires ctx width wires) basis)) := by
  refine (packed_output ctx width wires store basis).trans ?_
  apply congrArg CShape.Value.bits
  funext index
  let original := phasePosition width index
  let layout := CapacityQuery.layout width
  let same := post_layout_wires ctx width wires
  let placed := basisOfEqualWires layout (post ctx width).quantumLayout same
  have actual := basisOfEqualWires_value layout (post ctx width).quantumLayout same
    (placed.symm basis) original
  change (placed (placed.symm basis) (readout ctx width wires index).wire).val = _ at actual
  rw [Equiv.apply_symm_apply] at actual
  have converted (value : Fin 2) : decide (value.val = 1) = finTwoEquiv value := by
    fin_cases value <;> rfl
  have binary := BinaryBasis.bigEndianEquiv_bit (2 * width + width)
    (placed.symm basis) original
  refine (congrArg (fun value => decide (value = 1)) actual).trans
    ((converted _).trans (binary.symm.trans ?_))
  change (CapacityQuery.binaryIndex same basis).val.testBit original.rev.val =
    (CapacityQuery.binaryIndex same basis).val.testBit (2 * width + width - 1 - index.val)
  congr 1
  simp only [Fin.rev, original, phasePosition]
  omega

/-- The complete measured and packed Store preserves every actual older structural read. -/
lemma packed_lift_read {shape : CShape} (observed : CInputRef ctx shape)
    (store : Store (post ctx width)) (basis : (post ctx width).register.Index) :
    (packedStore ctx width wires store basis).read (liftInput ctx width observed) =
      store.read (liftInput ctx width observed) := by
  have working : (phaseRef ctx width).key ∉ (liftInput ctx width observed).storageKeys := by
    unfold phaseRef liftInput
    rw [MeasurementCells.liftWrite_key, MeasurementCells.liftInput_storageKeys]
    exact CInputRef.fresh_not_mem_storageKeys_underRetained observed
      ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh
  refine (Store.read_applyOp_of_not_mem_storageKeys _ (pack ctx width) _ working).trans ?_
  apply Circuit.writeMeasurementPath_read_input
  intro item present
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  rw [readout_key ctx width wires index]
  exact MeasurementCells.reference_not_mem_liftInput 2
    (observed.underRetained ctx.canonicalFreshKey (.bits (2 * width))
      ctx.canonicalFreshKey_fresh) (2 * width) index

/-- Complete conditional Reference entries after the actual phase measurement and paid pack. -/
lemma readout_reference (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (post ctx width) Reference ((CapacityQuery.model width).HiddenState × History))
    (observe : Store (post ctx width) → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((readoutCode ctx width wires).execute environment Reference state)
      (fun entry _ => observe entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry basis => observe (packedStore ctx width wires entry.1 basis))
        leftRef rightRef := by
  unfold readoutCode
  rw [Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  rw [BitWord.bitWord_instruction_execute]
  simp only [ExecutionState.referenceFiberSum_mapClassical]
  exact Circuit.measurementSequence_referenceFiberSum (environment := environment)
    (readouts ctx width wires) state _ leftRef rightRef

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
