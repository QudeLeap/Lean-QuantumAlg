/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Space
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Full live storage of the real sampled Shor observation -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private lemma member_visited
    (path : (memberReadout ctx width wires (.storage parameter.toCStorageRef)).Path)
    (visited : RuntimeCtx .quantum)
    (present : visited ∈
      (memberReadout ctx width wires (.storage parameter.toCStorageRef)).visitedContexts path) :
    visited = post ctx width := by
  let postCtx := post ctx width
  let physical : Circuit (CapacityQuery.model width) postCtx postCtx :=
    Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := DeclaredSource.model width (2 * width))
      (operations := BitWord.model) (classicalOracles := .empty) (readouts ctx width wires)
  let measured : List (RuntimeCtx .quantum) := physical.visitedContexts path.2.1
  have fixed : measured = List.replicate ((readouts ctx width wires).length + 1) postCtx :=
    Circuit.measurementSequence_visitedContexts (allowAllocation := true)
      (gates := AlgorithmGate.model) (oracles := DeclaredSource.model width (2 * width))
      (operations := BitWord.model) (classicalOracles := .empty) (readouts ctx width wires) path.2.1
  change visited ∈ (([postCtx, postCtx] ++ [postCtx]) ++ (measured ++ [postCtx])) at present
  simp only [fixed, List.mem_append, List.mem_cons, List.not_mem_nil, or_self, or_false] at present
  rcases present with same | measured | same
  · exact same
  · exact (List.mem_replicate.mp measured).2
  · exact same

private lemma allocate_resident_le (path : (allocate ctx width).Path) :
    (allocate ctx width).peakResidentSpace path ≤ (post ctx width).residentSpace := by
  let packed := Circuit.retain (model := CapacityQuery.model width) ctx ctx.canonicalFreshKey
    (.bits (2 * width)) ctx.canonicalFreshKey_fresh
  let cells := MeasurementCells.allocate (model := CapacityQuery.model width)
    (packedContext ctx width) 2 (2 * width)
  have inner : (packedContext ctx width).residentSpace ≤ (post ctx width).residentSpace := by
    unfold post
    rw [MeasurementCells.context_residentSpace]
    exact fun axis => Nat.le_add_left _ _
  have packedBound := (Circuit.peakResidentSpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh path.1).le.trans inner
  have allocatedBound := MeasurementCells.allocate_peakResidentSpace
    (model := CapacityQuery.model width) (packedContext ctx width) 2 (2 * width) path.2
  exact (Circuit.peakResidentSpace_seq packed cells path).le.trans
    (SpacePool.max_le packedBound allocatedBound)

/-- The charged draw is the only part adding scratch beyond the retained observation cells. -/
lemma code_resident_le (path : (code ctx width wires modulus sample parameter).Path) :
    (code ctx width wires modulus sample parameter).peakResidentSpace path ≤
      (post ctx width).residentSpace + Sampler.Capacity.additionalSpace .quantum width := by
  have before : ctx.residentSpace ≤ (post ctx width).residentSpace := by
    unfold post
    rw [MeasurementCells.context_residentSpace]
    unfold packedContext
    rw [RuntimeCtx.residentSpace_addRetained]
    exact fun axis => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have after : (post ctx width).residentSpace ≤
      (post ctx width).residentSpace + Sampler.Capacity.additionalSpace .quantum width :=
    fun axis => Nat.le_add_right _ _
  let drawn := Sampler.Capacity.draw (model := CapacityQuery.model width) modulus sample parameter
  let retained := allocate ctx width
  let member := memberReadout ctx width wires (.storage parameter.toCStorageRef)
  let budget := (post ctx width).residentSpace + Sampler.Capacity.additionalSpace .quantum width
  have drawBound := (Sampler.Capacity.draw_resident_le (model := CapacityQuery.model width)
    modulus sample parameter path.1).trans (add_le_add before le_rfl)
  have memberBound := Circuit.peakResidentSpace_le_of_visited member path.2.2 budget
    (fun visited present => (member_visited parameter wires path.2.2 visited present) ▸ after)
  refine (Circuit.peakResidentSpace_seq drawn (retained.seq member) path).le.trans
    (SpacePool.max_le drawBound ?_)
  exact (Circuit.peakResidentSpace_seq retained member path.2).le.trans
    (SpacePool.max_le ((allocate_resident_le path.2.1).trans after) memberBound)

private lemma allocate_auxiliary_le (path : (allocate ctx width).Path) :
    (allocate ctx width).peakAuxiliarySpace path ≤ (post ctx width).auxiliarySpace := by
  let packed := Circuit.retain (model := CapacityQuery.model width) ctx ctx.canonicalFreshKey
    (.bits (2 * width)) ctx.canonicalFreshKey_fresh
  let cells := MeasurementCells.allocate (model := CapacityQuery.model width)
    (packedContext ctx width) 2 (2 * width)
  have inner : (packedContext ctx width).auxiliarySpace ≤ (post ctx width).auxiliarySpace := by
    unfold post
    rw [MeasurementCells.context_auxiliarySpace]
    exact fun axis => Nat.le_add_left _ _
  have packedBound := (Circuit.peakAuxiliarySpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh path.1).le.trans inner
  have allocatedBound := MeasurementCells.allocate_peakAuxiliarySpace
    (model := CapacityQuery.model width) (packedContext ctx width) 2 (2 * width) path.2
  exact (Circuit.peakAuxiliarySpace_seq packed cells path).le.trans
    (SpacePool.max_le packedBound allocatedBound)

/-- The charged draw is the only part adding scratch beyond the retained observation cells. -/
lemma code_auxiliary_le (path : (code ctx width wires modulus sample parameter).Path) :
    (code ctx width wires modulus sample parameter).peakAuxiliarySpace path ≤
      (post ctx width).auxiliarySpace + Sampler.Capacity.additionalSpace .quantum width := by
  have before : ctx.auxiliarySpace ≤ (post ctx width).auxiliarySpace := by
    unfold post
    rw [MeasurementCells.context_auxiliarySpace]
    unfold packedContext
    rw [RuntimeCtx.auxiliarySpace_addRetained]
    exact fun axis => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have after : (post ctx width).auxiliarySpace ≤
      (post ctx width).auxiliarySpace + Sampler.Capacity.additionalSpace .quantum width :=
    fun axis => Nat.le_add_right _ _
  let drawn := Sampler.Capacity.draw (model := CapacityQuery.model width) modulus sample parameter
  let retained := allocate ctx width
  let member := memberReadout ctx width wires (.storage parameter.toCStorageRef)
  let budget := (post ctx width).auxiliarySpace + Sampler.Capacity.additionalSpace .quantum width
  have drawBound := (Sampler.Capacity.draw_auxiliary_le (model := CapacityQuery.model width)
    modulus sample parameter path.1).trans (add_le_add before le_rfl)
  have memberBound := Circuit.peakAuxiliarySpace_le_of_visited member path.2.2 budget
    (fun visited present => (member_visited parameter wires path.2.2 visited present) ▸ after)
  refine (Circuit.peakAuxiliarySpace_seq drawn (retained.seq member) path).le.trans
    (SpacePool.max_le drawBound ?_)
  exact (Circuit.peakAuxiliarySpace_seq retained member path.2).le.trans
    (SpacePool.max_le ((allocate_auxiliary_le path.2.1).trans after) memberBound)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
