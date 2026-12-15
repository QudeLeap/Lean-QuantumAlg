/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope

/-! # Both paid loads and the actual live lexical bit are charged by the same scope -/

namespace QuantumAlg.EncodedBit.StoredWordScope

noncomputable section

open QuantumAlg Execution GateSpec BinaryLabelEncoding

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
  (key : StorageKey) (fresh : key ∉ ctx.keys)

private lemma pure_weight {caller : RuntimeCtx .quantum}
    (program : UnitaryCircuit AlgorithmGate.model .empty caller.quantumLayout) (path : Unit) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := true) program).resourcePool path) = 0 := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (program.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost program BitWord.model services]
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        program BitWord.model services (.classicalOperation coordinate)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | _ => rfl

/-- Exactly two paid n-bit reads and four actual scratch-clear instructions are executed. -/
lemma code_classical_weight (gates : List (GateSpec encoding))
    (path : (code (services := services) physical sameWires target input key fresh gates).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires target input key fresh gates).resourcePool path) = 2 * (n + 2) := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList
      ((load physical sameWires target input key fresh).eventTrace path.1 ++
        ((native physical sameWires key fresh gates).eventTrace BitWord.model services ++
          (load physical sameWires target input key fresh).eventTrace path.2.2))) = _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    ResourcePool.weightedCount_add, ResourcePool.weightedCount_add]
  have first := StoredWordInput.code_classical_weight physical
    (scoped_wires physical sameWires key fresh) target (source input key fresh)
    (scratch key fresh) path.1
  have last := StoredWordInput.code_classical_weight physical
    (scoped_wires physical sameWires key fresh) target (source input key fresh)
    (scratch key fresh) path.2.2
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((load physical sameWires target input key fresh).eventTrace path.1)) =
      n + 2 at first
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((load physical sameWires target input key fresh).eventTrace path.2.2)) =
      n + 2 at last
  rw [first, last]
  have middle := pure_weight (services := services)
    (native physical sameWires key fresh gates) path.2.1
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((native physical sameWires key fresh gates).eventTrace
      BitWord.model services)) = 0 at middle
  rw [middle]
  omega

/-- Every quantum event is retained between the two actual loader event traces. -/
lemma code_eventTrace (gates : List (GateSpec encoding))
    (path : (code (services := services) physical sameWires target input key fresh gates).Path) :
    (code physical sameWires target input key fresh gates).eventTrace path =
      (load physical sameWires target input key fresh).eventTrace path.1 ++
        ((native physical sameWires key fresh gates).eventTrace BitWord.model services ++
          (load physical sameWires target input key fresh).eventTrace path.2.2) := rfl

private lemma loadCode_visited {caller : RuntimeCtx .quantum}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = caller.quantumLayout.wires)
    (target : EncodedBit.Word encoding n) (input : CInputRef caller (.unsignedWord n))
    (scratch : CWriteRef caller .bit) (positions : List (Fin n))
    (path : (StoredWordInput.loadCode (services := services) physical sameWires target
      input scratch positions).Path) (frame : RuntimeCtx .quantum)
    (present : frame ∈ (StoredWordInput.loadCode physical sameWires target input scratch
      positions).visitedContexts path) : frame = caller := by
  induction positions with
  | nil => exact List.mem_singleton.mp present
  | cons position rest ih =>
      rcases List.mem_append.mp present with first | later
      · cases selected : path.1.2 <;>
          simpa only [StoredWordInput.bitCode, Circuit.visitedContexts, BitWord.instruction,
            selected, List.mem_append, List.mem_singleton, or_self] using first
      · exact ih path.2 later

private lemma load_visited
    (path : (load (services := services) physical sameWires target input key fresh).Path)
    (frame : RuntimeCtx .quantum)
    (present : frame ∈ (load physical sameWires target input key fresh).visitedContexts path) :
    frame = workCtx key fresh := by
  rcases List.mem_append.mp present with first | later
  · exact List.mem_singleton.mp first
  · rcases List.mem_append.mp later with middle | last
    · exact loadCode_visited physical (scoped_wires physical sameWires key fresh) target
        (source input key fresh) (scratch key fresh) _ _ frame middle
    · exact List.mem_singleton.mp last

private lemma body_visited (gates : List (GateSpec encoding))
    (path : (body (services := services) physical sameWires target input key fresh gates).Path)
    (frame : RuntimeCtx .quantum)
    (present : frame ∈ (body physical sameWires target input key fresh gates).visitedContexts
      path) : frame = workCtx key fresh := by
  rcases List.mem_append.mp present with first | later
  · exact load_visited physical sameWires target input key fresh path.1 frame first
  · rcases List.mem_append.mp later with middle | last
    · exact List.mem_singleton.mp middle
    · exact load_visited physical sameWires target input key fresh path.2.2 frame last

/-- The actual paid loader visits exactly its supplied complete extended context. -/
lemma load_peakResidentSpace
    (path : (load (services := services) physical sameWires target input key fresh).Path) :
    (load physical sameWires target input key fresh).peakResidentSpace path =
      (workCtx key fresh).residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro frame present
    exact (congrArg RuntimeCtx.residentSpace
      (load_visited physical sameWires target input key fresh path frame present)).le
  · exact Circuit.input_residentSpace_le_peak _ path

lemma load_peakAuxiliarySpace
    (path : (load (services := services) physical sameWires target input key fresh).Path) :
    (load physical sameWires target input key fresh).peakAuxiliarySpace path =
      (workCtx key fresh).auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro frame present
    exact (congrArg RuntimeCtx.auxiliarySpace
      (load_visited physical sameWires target input key fresh path frame present)).le
  · exact Circuit.input_auxiliarySpace_le_peak _ path

/-- The actual scratch bit is resident at the peak, besides every incoming live system. -/
lemma code_peakResidentSpace (gates : List (GateSpec encoding))
    (path : (code (services := services) physical sameWires target input key fresh gates).Path) :
    (code physical sameWires target input key fresh gates).peakResidentSpace path =
      SpacePool.ofShape .bit + ctx.residentSpace := by
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (body physical sameWires target input key fresh gates)).Path at path
  have actual : (body physical sameWires target input key fresh gates).peakResidentSpace path =
      (workCtx key fresh).residentSpace := by
    apply le_antisymm
    · apply Circuit.peakResidentSpace_le_of_visited
      intro frame present
      exact (congrArg RuntimeCtx.residentSpace
        (body_visited physical sameWires target input key fresh gates path frame present)).le
    · exact Circuit.input_residentSpace_le_peak
        (body physical sameWires target input key fresh gates) path
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (body physical sameWires target input key fresh gates)).peakResidentSpace path = _
  rw [Circuit.peakResidentSpace_workspace, actual]
  change SpacePool.max ctx.residentSpace
    (SpacePool.ofShape .bit + ctx.residentSpace) = _
  apply SpacePool.max_eq_right
  exact le_add_of_nonneg_left zero_le

/-- The same lexical bit contributes to auxiliary space until the actual scope exit. -/
lemma code_peakAuxiliarySpace (gates : List (GateSpec encoding))
    (path : (code (services := services) physical sameWires target input key fresh gates).Path) :
    (code physical sameWires target input key fresh gates).peakAuxiliarySpace path =
      SpacePool.ofShape .bit + ctx.auxiliarySpace := by
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (body physical sameWires target input key fresh gates)).Path at path
  have actual : (body physical sameWires target input key fresh gates).peakAuxiliarySpace path =
      (workCtx key fresh).auxiliarySpace := by
    apply le_antisymm
    · apply Circuit.peakAuxiliarySpace_le_of_visited
      intro frame present
      exact (congrArg RuntimeCtx.auxiliarySpace
        (body_visited physical sameWires target input key fresh gates path frame present)).le
    · exact Circuit.input_auxiliarySpace_le_peak
        (body physical sameWires target input key fresh gates) path
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (body physical sameWires target input key fresh gates)).peakAuxiliarySpace path = _
  rw [Circuit.peakAuxiliarySpace_workspace, actual]
  change SpacePool.max ctx.auxiliarySpace
    (SpacePool.ofShape .bit + ctx.auxiliarySpace) = _
  apply SpacePool.max_eq_right
  exact le_add_of_nonneg_left zero_le

end

end QuantumAlg.EncodedBit.StoredWordScope
