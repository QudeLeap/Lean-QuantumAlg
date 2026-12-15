/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Execution
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Resources

/-!
# A fixed hybrid body inside the real paid load/scratch/unload scope

This supports the existing measurement, query and phase programs without
choosing a Circuit from a Store value. It states the actual composition,
trace and space, not correctness of an arbitrary supplied point algorithm.
Cleanup requires that actual body's modulus and workspace preservation.
The concrete two-forward-native consumer proves those arithmetic obligations.
-/

namespace QuantumAlg.EncodedBit.StoredWordScope

noncomputable section

open QuantumAlg Execution GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
  (key : StorageKey) (fresh : key ∉ ctx.keys)
  (program : Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh))

/-- The chronological native paths contain the complete real hybrid body path in between loads. -/
lemma hybridBody_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (workCtx key fresh) Reference (services.HiddenState × History)) :
    (hybridBody physical sameWires target input key fresh program).execute environment
      Reference state =
      ((load physical sameWires target input key fresh).execute environment Reference
        (program.execute environment Reference
          ((load physical sameWires target input key fresh).execute environment Reference
            state))).mapHistory (fun history =>
              (history.1, (history.2.1.1.1, (history.2.1.1.2,
                (history.2.1.2, history.2.2))))) := by
  unfold hybridBody
  rw [Circuit.execute_seq, Circuit.execute_seq]
  dsimp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Real scratch push/pop retains all Store, service, path and quantum-reference correlations. -/
lemma hybridCode_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (hybridCode physical sameWires target input key fresh program).execute environment
      Reference state =
      State.popWorkspace key .bit fresh
        (((load physical sameWires target input key fresh).execute environment Reference
          (program.execute environment Reference
            ((load physical sameWires target input key fresh).execute environment Reference
              (state.pushWorkspace key .bit fresh)))).mapHistory (fun history =>
                (history.1, (history.2.1.1.1, (history.2.1.1.2,
                  (history.2.1.2, history.2.2)))))) := by
  unfold hybridCode
  rw [Circuit.execute_workspace, hybridBody_execute]
  apply congrArg (State.popWorkspace key .bit fresh)
  dsimp only [State.mapHistory]

/-- The body's actual events remain between both complete charged loading traces. -/
lemma hybridCode_eventTrace
    (path : (hybridCode physical sameWires target input key fresh program).Path) :
    (hybridCode physical sameWires target input key fresh program).eventTrace path =
      (load physical sameWires target input key fresh).eventTrace path.1 ++
        (program.eventTrace path.2.1 ++
          (load physical sameWires target input key fresh).eventTrace path.2.2) := rfl

/-- Both n+2 boundary costs are added to every actually selected hybrid body path. -/
lemma hybridCode_classical_weight
    (path : (hybridCode physical sameWires target input key fresh program).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((hybridCode physical sameWires target input key fresh program).resourcePool path) =
      2 * (n + 2) + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (program.resourcePool path.2.1) := by
  rw [Circuit.resourcePool, hybridCode_eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_append, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_add]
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
  change (n + 2) + (_ + (n + 2)) = 2 * (n + 2) + _
  simp only [Circuit.resourcePool]
  omega

/-- The actual body context already contains the real scratch bit and every live quantum system. -/
lemma hybridCode_peakResidentSpace
    (path : (hybridCode physical sameWires target input key fresh program).Path) :
    (hybridCode physical sameWires target input key fresh program).peakResidentSpace path =
      program.peakResidentSpace path.2.1 := by
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    ((load physical sameWires target input key fresh).seq
      (program.seq (load physical sameWires target input key fresh)))).Path at path
  have bodyBound := Circuit.input_residentSpace_le_peak program path.2.1
  have parentBound : ctx.residentSpace ≤ (workCtx key fresh).residentSpace := by
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_of_nonneg_left zero_le
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    ((load physical sameWires target input key fresh).seq
      (program.seq (load physical sameWires target input key fresh)))).peakResidentSpace path = _
  rw [Circuit.peakResidentSpace_workspace,
    Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_seq,
    load_peakResidentSpace, load_peakResidentSpace]
  apply SpacePool.ext
  intro axis
  have bodyAxis : (workCtx key fresh).residentSpace axis ≤
      program.peakResidentSpace path.2.1 axis := bodyBound axis
  have parentAxis : ctx.residentSpace axis ≤ (workCtx key fresh).residentSpace axis :=
    parentBound axis
  change max (ctx.residentSpace axis)
    (max ((workCtx key fresh).residentSpace axis)
      (max (program.peakResidentSpace path.2.1 axis) ((workCtx key fresh).residentSpace axis))) = _
  omega

lemma hybridCode_peakAuxiliarySpace
    (path : (hybridCode physical sameWires target input key fresh program).Path) :
    (hybridCode physical sameWires target input key fresh program).peakAuxiliarySpace path =
      program.peakAuxiliarySpace path.2.1 := by
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    ((load physical sameWires target input key fresh).seq
      (program.seq (load physical sameWires target input key fresh)))).Path at path
  have bodyBound := Circuit.input_auxiliarySpace_le_peak program path.2.1
  have parentBound : ctx.auxiliarySpace ≤ (workCtx key fresh).auxiliarySpace := by
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_of_nonneg_left zero_le
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    ((load physical sameWires target input key fresh).seq
      (program.seq (load physical sameWires target input key fresh)))).peakAuxiliarySpace path = _
  rw [Circuit.peakAuxiliarySpace_workspace,
    Circuit.peakAuxiliarySpace_seq, Circuit.peakAuxiliarySpace_seq,
    load_peakAuxiliarySpace, load_peakAuxiliarySpace]
  apply SpacePool.ext
  intro axis
  have bodyAxis : (workCtx key fresh).auxiliarySpace axis ≤
      program.peakAuxiliarySpace path.2.1 axis := bodyBound axis
  have parentAxis : ctx.auxiliarySpace axis ≤ (workCtx key fresh).auxiliarySpace axis :=
    parentBound axis
  change max (ctx.auxiliarySpace axis)
    (max ((workCtx key fresh).auxiliarySpace axis)
      (max (program.peakAuxiliarySpace path.2.1 axis)
        ((workCtx key fresh).auxiliarySpace axis))) = _
  omega

end

end QuantumAlg.EncodedBit.StoredWordScope
