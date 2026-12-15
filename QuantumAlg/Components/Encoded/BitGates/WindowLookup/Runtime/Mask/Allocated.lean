/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Form the fixed mask levels from the actual allocated bits and original owned targets -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace
open Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
  (distinct : cells.Distinct)

include distinct in
private lemma original_identities :
    (Identities (leafEntries (allocatedLeaves target cells))).Nodup := by
  have allEntries := allocatedPartition_covers target cells distinct
  have allIds := (((allEntries.flatMap_right RuntimeEntry.quantumWires).map
    QuantumWire.identity).nodup_iff).mpr target.slicedContext.identitiesNodup
  have pieces : (Identities (leafEntries (allocatedLeaves target cells)) ++
      (allocatedFrame target cells).physicalIdx).Nodup := by
    simpa only [partitionEntries, Identities, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires,
      List.flatMap_append, List.map_append] using allIds
  exact (List.nodup_append'.mp pieces).1

/-- Lift the real allocated bit / target pairs into the original physical view. -/
def Layout.fromAllocated : Layout target.slicedContext where
  intervals := [allocatedLeaves target cells]
  bits := by
    intro interval included leaf owned
    obtain rfl := List.mem_singleton.mp included
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp owned
    rfl
  keys := by
    simpa only [orderedEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      allocatedLeaves_entries_keys_nodup target cells distinct
  identities := by
    simpa only [orderedEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      original_identities target cells distinct
  present := by
    simpa only [orderedEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      allocatedLeaves_entries_present target cells

variable {oracles : OracleModel} {services : ClassicalOracleModel}

/-- Execute the actual fixed layer pass on the original caller register. -/
def allocatedPass (height : Nat) (reverseOrder transpose : Bool) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  Circuit.ownedLayoutView (allowAllocation := false) target.sliceView
    (pass (Layout.fromAllocated target cells distinct) height reverseOrder transpose)

/-- The existing view keeps exactly the same actual quantum time. -/
lemma allocatedPass_quantumTime (height : Nat) (reverseOrder transpose : Bool)
    (path : (allocatedPass (oracles := oracles) (services := services)
      target cells distinct height reverseOrder transpose).Path) :
    (allocatedPass target cells distinct height reverseOrder transpose).quantumTime path ≤ height :=
  (Circuit.quantumTime_ownedLayoutView target.sliceView _ path).trans_le
    (pass_quantumTime (Layout.fromAllocated target cells distinct)
      height reverseOrder transpose path)

/-- The original full caller record carries the selected pulse path through the grouping view. -/
def allocatedPath (height : Nat) (reverseOrder transpose : Bool) (store : Store ctx) :
    (allocatedPass (oracles := oracles) (services := services)
      target cells distinct height reverseOrder transpose).Path :=
  passPath (Layout.fromAllocated target cells distinct) height reverseOrder transpose
    (target.sliceView.store store)

/-- Lift the exact selected physical operator without altering the original quantum frame. -/
def allocatedOperator (height : Nat) (reverseOrder transpose : Bool)
    (environment : oracles.Interpretation) (store : Store ctx) : UnitaryOperator ctx.register :=
  target.sliceView.liftUnitary
    (passOperator (services := services) (Layout.fromAllocated target cells distinct)
      height reverseOrder transpose environment (target.sliceView.store store))

/-- No caller entry is changed by the actual code of a complete positioned pass. -/
lemma allocatedPass_execute (height : Nat) (reverseOrder transpose : Bool)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (allocatedPass target cells distinct height reverseOrder transpose)
      (fun store => (store,
        allocatedPath target cells distinct height reverseOrder transpose store))
      (allocatedOperator (services := services) target cells distinct height reverseOrder transpose
        environment.quantum) environment Reference state := by
  let layout := Layout.fromAllocated target cells distinct
  let view := target.sliceView
  have actual := OwnedLayoutView.storeUnitary_record_execute (allowAllocation := false) view
    (pass layout height reverseOrder transpose)
    (fun store => (store, passPath layout height reverseOrder transpose store))
    (passOperator (services := services) layout height reverseOrder transpose
      environment.quantum) environment
    (fun ref {_} _ prior => pass_execute layout height reverseOrder transpose
      environment ref prior) Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at actual ⊢
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  exact congrArg (fun store => (store, (entry.2.1, (entry.2.2,
    passPath (services := services) layout height reverseOrder transpose
      (view.store entry.1))))) (view.store.symm_apply_apply entry.1)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
