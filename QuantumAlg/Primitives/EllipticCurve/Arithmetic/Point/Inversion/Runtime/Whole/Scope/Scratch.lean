/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Separation
import all QuantumAlg.Components.Classical.CounterDispatch.Readout
import all QuantumAlg.Core.Execution.Trace.Bounds

/-!
# One actual fresh scratch lifetime around all fixed runtime EEA arms

The outer lexical bit exists before the two actual common constant cells
and all paid width dispatch. Every child receives that same real head.
One actual selected native clear follows the complete consumer before the
bit is popped. The original quantum bank and its separate once-only seed
are untouched by these classical workspace constructors.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope.Scratch

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit ClassicalRoutines.CounterDispatch

/-- Actual context containing the one new lexical bit outside every constant and width scope. -/
abbrev context (outer : RuntimeCtx .quantum) :=
  outer.addWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh

/-- The writable scratch is the real new lexical head, rather than an arbitrary old alias. -/
def head (outer : RuntimeCtx .quantum) : CWriteRef (context outer) .bit :=
  CWriteRef.workspaceHead outer outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh

/-- Every original structural source reference is lifted through that actual workspace. -/
def input {w : Nat} {outer : RuntimeCtx .quantum}
    (source : CInputRef outer (.unsignedWord (w + 1))) :
    CInputRef (context outer) (.unsignedWord (w + 1)) :=
  source.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh

/-- Classical lexical entry retains the full ordered physical quantum bank. -/
lemma scratch_context_quantumWires (outer : RuntimeCtx .quantum) :
    (context outer).quantumLayout.wires = outer.quantumLayout.wires := rfl

/-- The bit is charged as real resident storage while all inner scopes are live. -/
lemma scratch_context_residentSpace (outer : RuntimeCtx .quantum) :
    (context outer).residentSpace = SpacePool.ofShape .bit + outer.residentSpace :=
  RuntimeCtx.residentSpace_addWorkspace outer outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh

/-- The same actual bit is additional auxiliary storage. -/
lemma scratch_context_auxiliarySpace (outer : RuntimeCtx .quantum) :
    (context outer).auxiliarySpace = SpacePool.ofShape .bit + outer.auxiliarySpace :=
  RuntimeCtx.auxiliarySpace_addWorkspace outer outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh

variable {w : Nat} {outer : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (backwards : Bool)
  (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    outer.quantumLayout.wires)
  (source : CInputRef outer (.unsignedWord (w + 1)))

/-- Real fresh ownership discharges the inner original-p source separation internally. -/
lemma scratch_source_separate :
    (scratchInConstants (w := w) (head outer)).key ∉
      (Constants.Scope.refs (input source)).input.storageKeys :=
  scoped_fresh_scratch_input source

/-- The new bit and the first real common-word head cannot alias. -/
lemma scratch_plus_separate :
    (scratchInConstants (w := w) (head outer)).key ≠
      (Constants.Scope.refs (input source)).plus.key :=
  scoped_scratch_ne_plus (input source) (head outer)

/-- The second common-word allocation also avoids the actual outer bit. -/
lemma scratch_half_separate :
    (scratchInConstants (w := w) (head outer)).key ≠
      (Constants.Scope.refs (input source)).half.key :=
  scoped_scratch_ne_half (input source) (head outer)

/-- The complete fixed capacity-only consumer shares the actual scratch across all stored arms. -/
def consumer : Circuit (StoredBits.model services) (context outer) (context outer) :=
  withConstants (services := services) role backwards
    (same.trans (scratch_context_quantumWires outer).symm) (input source) (head outer)

/-- One real paid operation clears the still-owned bit after its final use. -/
def cleanup : Circuit (StoredBits.model services) (context outer) (context outer) :=
  Native.leaf (model := StoredBits.model services) (allowAllocation := true)
    (clearBitOp (head outer))

/-- Keep the full consuming history followed by the genuine fresh cleanup output. -/
def body : Circuit (StoredBits.model services) (context outer) (context outer) :=
  .seq (consumer (services := services) role backwards same source)
    (cleanup (services := services) (outer := outer))

/-- One actual workspace surrounds preparation, dispatch, every selected body and final clear. -/
def code : Circuit (StoredBits.model services) outer outer :=
  Circuit.workspace (model := StoredBits.model services)
    outer outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
    (body (services := services) role backwards same source)

/-- The cleanup record really returns a zero head for every incoming scratch value. -/
lemma scratch_cleanup_zero (store : Store (context outer)) :
    ((Native.step (model := StoredBits.model services) (allowAllocation := true)
      (clearBitOp (head outer)) store).1.read (readBit (head outer))).toBool = false :=
  clearBit_read (head outer) store

/-- Actual cleanup preserves every structural old operand by freshness of its only output key. -/
lemma scratch_cleanup_old_read (store : Store (context outer)) {shape : CShape}
    (observed : CInputRef outer shape) :
    (Native.step (model := StoredBits.model services) (allowAllocation := true)
      (clearBitOp (head outer)) store).1.read
        (observed.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh) =
      store.read
        (observed.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh) := by
  apply Store.read_applyOp_of_not_mem_storageKeys store (clearBitOp (head outer))
  change outer.canonicalFreshKey ∉
    (observed.underWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => outer.canonicalFreshKey_fresh
    (CInputRef.storageKeys_subset_context observed present)

/-- Complete CQ cleanup retains all old paths and the actual new native output in order. -/
lemma scratch_body_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context outer) Reference (services.HiddenState × History)) :
    (body (services := services) role backwards same source).execute
        environment Reference state =
      ((consumer (services := services) role backwards same source).execute
        environment Reference state).mapClassical (fun entry =>
          let actual := Native.step (model := StoredBits.model services) (allowAllocation := true)
            (clearBitOp (head outer)) entry.1
          (actual.1, (entry.2.1, (entry.2.2.1, (entry.2.2.2, actual.2))))) := by
  unfold body cleanup
  rw [Circuit.execute_seq, Native.leaf_execute]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- All actual pushes, paid records, service state and Reference survive the complete wrapper. -/
lemma scratch_code_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    (code (services := services) role backwards same source).execute
        environment Reference state =
      State.popWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
        (((consumer (services := services) role backwards same source).execute
          environment Reference
          (state.pushWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh)
          ).mapClassical (fun entry =>
            let actual := Native.step (model := StoredBits.model services)
              (allowAllocation := true) (clearBitOp (head outer)) entry.1
            (actual.1, (entry.2.1, (entry.2.2.1, (entry.2.2.2, actual.2)))))) := by
  change State.popWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
    ((body (services := services) role backwards same source).execute environment Reference
      (state.pushWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh)) = _
  rw [scratch_body_execute (services := services) role backwards same source]
  apply congrArg (State.popWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh)
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual complete trace includes the cleanup event after every inner path. -/
lemma scratch_code_eventTrace
    (path : (code (services := services) role backwards same source).Path) :
    (code (services := services) role backwards same source).eventTrace path =
      (consumer (services := services) role backwards same source).eventTrace path.1 ++
        [.classicalOperation (BitWord.selectedCoordinate (execution := StoredBits.model services)
          (clearBitOp (head outer)).label)] := by
  change (consumer (services := services) role backwards same source).Path ×
    (Native.leaf (model := StoredBits.model services) (allowAllocation := true)
      (clearBitOp (head outer))).Path at path
  change (consumer (services := services) role backwards same source).eventTrace path.1 ++
    (Native.leaf (model := StoredBits.model services) (allowAllocation := true)
      (clearBitOp (head outer))).eventTrace path.2 = _
  have cleared := Native.leaf_eventTrace (model := StoredBits.model services)
    (allowAllocation := true) (clearBitOp (head outer)) path.2
  exact congrArg
    (fun trace : List (Resource.Event (StoredBits.model services)) =>
      (consumer (services := services) role backwards same source).eventTrace path.1 ++ trace)
    cleared

/-- The final clear costs one actual classical operation beside the complete consuming path. -/
lemma scratch_code_classical_weight
    (path : (code (services := services) role backwards same source).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((code (services := services) role backwards same source).resourcePool path) =
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((consumer (services := services) role backwards same source).resourcePool path.1) + 1 := by
  rw [Circuit.resourcePool, scratch_code_eventTrace, ResourcePool.ofList_append,
    ResourcePool.weightedCount_add]
  simp only [Circuit.resourcePool, ResourcePool.weightedCount_ofList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Resource.Event.classicalOperationWeight, Nat.add_zero]

/-- The bit's actual resident storage is present on every path, including invalid-width arms. -/
lemma scratch_code_bit_le_peakResident
    (path : (code (services := services) role backwards same source).Path) :
    SpacePool.ofShape .bit + outer.residentSpace ≤
      (code (services := services) role backwards same source).peakResidentSpace path := by
  rw [← scratch_context_residentSpace outer]
  unfold code at path ⊢
  rw [Circuit.peakResidentSpace_workspace]
  exact ((body (services := services) role backwards same source).input_residentSpace_le_peak
    path).trans (SpacePool.le_max_right _ _)

/-- The same real lifetime charges the additional auxiliary bit on every complete path. -/
lemma scratch_code_bit_le_peakAuxiliary
    (path : (code (services := services) role backwards same source).Path) :
    SpacePool.ofShape .bit + outer.auxiliarySpace ≤
      (code (services := services) role backwards same source).peakAuxiliarySpace path := by
  rw [← scratch_context_auxiliarySpace outer]
  unfold code at path ⊢
  rw [Circuit.peakAuxiliarySpace_workspace]
  exact ((body (services := services) role backwards same source).input_auxiliarySpace_le_peak
    path).trans (SpacePool.le_max_right _ _)

end

end Inversion.Runtime.Whole.Scope.Scratch

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
