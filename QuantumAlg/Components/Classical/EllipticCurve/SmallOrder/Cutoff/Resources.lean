/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Native resources of the stored-order cutoff

Loading the search bound, comparing the stored order, and complementing the
result all contribute their actual native coordinates. The sole scratch word
has capacity plus one bits and remains live alongside the entire caller Store.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {capacity : Nat}

/-- The actual unsigned comparison includes the extra capacity bit. -/
def comparisonEvent (model : ExecutionModel) [BitWord.Selected model] (capacity : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordBinary .lessThan (capacity + 1)))

/-- The comparison result is complemented by one real bit instruction. -/
def complementEvent (model : ExecutionModel) [BitWord.Selected model] : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) (.bit .not))

/-- The independent allowance includes constant loading and both decision instructions. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (capacity : Nat) :
    ResourcePool model :=
  ConstantWord.envelope model (capacity + 1) +
    (ResourcePool.singleton (comparisonEvent model capacity) +
      ResourcePool.singleton (complementEvent model))

/-- The two decision instructions appear in their actual execution order. -/
lemma decision_eventTrace (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (path : (decision (model := model) order bound output).Path) :
    (decision (model := model) order bound output).eventTrace path =
      [comparisonEvent model capacity, complementEvent model] := by
  change (BitWord.instruction (execution := model) (compareOp order bound output)).eventTrace
    path.1 ++ (BitWord.instruction (execution := model) (complementOp output)).eventTrace
      path.2 = _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- Every path pays for the width-many constant bits and both actual decision instructions. -/
lemma body_pool_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (path : (body (model := model) order bound output).Path) :
    (body (model := model) order bound output).resourcePool path ≤ envelope model capacity := by
  change ResourcePool.ofList
    ((ConstantWord.circuit (model := model) bound (scanBound capacity)).eventTrace path.1 ++
      (decision (model := model) order bound output).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, decision_eventTrace]
  exact add_le_add (ConstantWord.constantWord_pool_le bound (scanBound capacity) path.1) le_rfl

/-- Fresh lexical storage does not remove any native instruction from the resource pool. -/
lemma into_pool_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) (path : (into (model := model) order output).Path) :
    (into (model := model) order output).resourcePool path ≤ envelope model capacity := by
  exact withCellsFrom_pool_le (Transport.id ctx) (scratchShapes capacity)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells.head.ref (transport.liftWrite output)) (envelope model capacity)
    (fun cells _ transport _ selected => body_pool_le _ _ _ selected) path

/-- The independent serial bound charges both possible native instructions per loaded bit. -/
def depthBound (duration : Resource.Event model → Nat) (capacity : Nat) : Nat :=
  (capacity + 1) * (duration (ConstantWord.shiftEvent model (capacity + 1)) +
    duration (ConstantWord.incrementEvent model (capacity + 1))) +
    (duration (comparisonEvent model capacity) + duration (complementEvent model))

/-- The actual body respects the serial native-duration bound. -/
lemma body_depth_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) order bound output).Path) :
    (body (model := model) order bound output).depth duration path ≤
      depthBound duration capacity := by
  change (ConstantWord.circuit (model := model) bound (scanBound capacity)).depth duration path.1 +
    ((BitWord.instruction (execution := model) (compareOp order bound output)).depth
      duration path.2.1 + (BitWord.instruction (execution := model) (complementOp output)).depth
        duration path.2.2) ≤ _
  rw [BitWord.bitWord_instruction_depth, BitWord.bitWord_instruction_depth]
  exact Nat.add_le_add_right
    (ConstantWord.constantWord_depth_le bound (scanBound capacity) duration path.1) _

/-- The lexical allocator preserves the same serial dependency bound. -/
lemma into_depth_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (into (model := model) order output).Path) :
    (into (model := model) order output).depth duration path ≤ depthBound duration capacity := by
  exact withCellsFrom_depth_le (Transport.id ctx) (scratchShapes capacity)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells.head.ref (transport.liftWrite output)) duration (depthBound duration capacity)
    (fun cells _ transport _ selected => body_depth_le _ _ _ duration selected) path

/-- The body uses the complete live context throughout constant loading and comparison. -/
lemma body_visited (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (path : (body (model := model) order bound output).Path) (visited : RuntimeCtx model.kind)
    (present : visited ∈ (body (model := model) order bound output).visitedContexts path) :
    visited = ctx := by
  change visited ∈
    (ConstantWord.circuit (model := model) bound (scanBound capacity)).visitedContexts path.1 ++
      [ctx, ctx] at present
  rcases List.mem_append.mp present with loading | comparison
  · exact ConstantWord.constantWord_fold_visited bound _ path.1 visited loading
  · simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using comparison

/-- The actual body adds no cells beyond its supplied complete live context. -/
lemma body_resident_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (path : (body (model := model) order bound output).Path) :
    (body (model := model) order bound output).peakResidentSpace path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  exact (body_visited order bound output path visited present) ▸ le_rfl

/-- The body's auxiliary roles are exactly those already present in its live context. -/
lemma body_auxiliary_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (path : (body (model := model) order bound output).Path) :
    (body (model := model) order bound output).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  exact (body_visited order bound output path visited present) ▸ le_rfl

/-- The allocated bound word is charged together with all resident caller storage. -/
lemma into_resident_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) (path : (into (model := model) order output).Path) :
    (into (model := model) order output).peakResidentSpace path ≤
      ((scratchShapes capacity).map SpacePool.ofShape).sum + ctx.residentSpace := by
  simpa only [add_zero, into, withCells] using
    withCellsFrom_resident_le (Transport.id ctx) (scratchShapes capacity)
      (fun cells _ transport _ => body (model := model) (transport.liftInput order)
        cells.head.ref (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        simpa only [zero_add] using body_resident_le
          (transport.liftInput order) cells.head.ref (transport.liftWrite output) selected) path

/-- All scratch bits count toward the auxiliary peak for the complete allocated program. -/
lemma into_auxiliary_le (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) (path : (into (model := model) order output).Path) :
    (into (model := model) order output).peakAuxiliarySpace path ≤
      ((scratchShapes capacity).map SpacePool.ofShape).sum + ctx.auxiliarySpace := by
  simpa only [add_zero, into, withCells] using
    withCellsFrom_auxiliary_le (Transport.id ctx) (scratchShapes capacity)
      (fun cells _ transport _ => body (model := model) (transport.liftInput order)
        cells.head.ref (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        simpa only [zero_add] using body_auxiliary_le
          (transport.liftInput order) cells.head.ref (transport.liftWrite output) selected) path

omit [BitWord.Selected model] in
/-- The sole scratch word has precisely capacity plus one classical bits. -/
lemma scratch_classicalBits :
    (((scratchShapes capacity).map (SpacePool.ofShape (kind := model.kind))).sum) .classicalBits =
      capacity + 1 := by
  simp [scratchShapes, SpacePool.ofShape, CShape.bitWidth]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff
