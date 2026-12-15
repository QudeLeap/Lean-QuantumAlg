/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted

/-!
# Actual common constant-cell ownership outside all runtime-width arms

The two real C+3-bit lexical workspaces exist before paid width extraction
and dispatch. Every fixed child receives their same real references. Four
actual preparation leaves precede the supplied fixed program; two actual
clears follow its final use and precede both genuine workspace pops.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants.Scope

noncomputable section

open Execution

/-- The first real lexical word key. -/
abbrev plusKey {kind : ProblemKind} (ctx : RuntimeCtx kind) := ctx.canonicalFreshKey

/-- First actual common-width workspace context. -/
abbrev plusCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :=
  ctx.addWorkspace (plusKey ctx) (.unsignedWord (capacity + 3)) ctx.canonicalFreshKey_fresh

/-- The next fresh key is computed from the actual first extended context. -/
abbrev halfKey {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :=
  (plusCtx ctx capacity).canonicalFreshKey

/-- Both common word cells are present in the genuine inner context. -/
abbrev context {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) :=
  (plusCtx ctx capacity).addWorkspace (halfKey ctx capacity) (.unsignedWord (capacity + 3))
    (plusCtx ctx capacity).canonicalFreshKey_fresh

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {capacity : Nat}

/-- The same original p read and actual two writable heads under their genuine lexical lifts. -/
def refs (input : CInputRef ctx (.unsignedWord capacity)) :
    Refs (context ctx capacity) capacity where
  input := (input.underWorkspace (plusKey ctx) (.unsignedWord (capacity + 3))
    ctx.canonicalFreshKey_fresh).underWorkspace (halfKey ctx capacity)
      (.unsignedWord (capacity + 3)) (plusCtx ctx capacity).canonicalFreshKey_fresh
  plus := (CWriteRef.workspaceHead ctx (plusKey ctx) (.unsignedWord (capacity + 3))
    ctx.canonicalFreshKey_fresh).underWorkspace (halfKey ctx capacity)
      (.unsignedWord (capacity + 3)) (plusCtx ctx capacity).canonicalFreshKey_fresh
  half := CWriteRef.workspaceHead (plusCtx ctx capacity) (halfKey ctx capacity)
    (.unsignedWord (capacity + 3)) (plusCtx ctx capacity).canonicalFreshKey_fresh

private lemma half_ne_plus (ctx : RuntimeCtx kind) (capacity : Nat) :
    halfKey ctx capacity ≠ plusKey ctx := by
  have fresh := (plusCtx ctx capacity).canonicalFreshKey_fresh
  change halfKey ctx capacity ∉ plusKey ctx :: ctx.keys at fresh
  intro same
  exact fresh (by rw [same]; exact List.mem_cons_self)

/-- Real freshness discharges the complete preparation separation contract. -/
lemma refs_separate (input : CInputRef ctx (.unsignedWord capacity)) : Separate (refs input) := by
  have sourceKeys : (refs input).input.storageKeys = input.storageKeys := by
    unfold refs
    rw [CInputRef.storageKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]
  constructor
  · exact (half_ne_plus ctx capacity).symm
  · change plusKey ctx ∉ (refs input).input.storageKeys
    rw [sourceKeys]
    exact fun present => ctx.canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context input present)
  · change halfKey ctx capacity ∉ (refs input).input.storageKeys
    rw [sourceKeys]
    intro present
    have fresh := (plusCtx ctx capacity).canonicalFreshKey_fresh
    exact fresh (List.mem_cons_of_mem _ (CInputRef.storageKeys_subset_context input present))

/-- Allocate the two real cells in precisely the program's actual lexical order. -/
def pushed (store : Store ctx) : Store (context ctx capacity) :=
  (store.pushWorkspace (plusKey ctx) (.unsignedWord (capacity + 3))
    ctx.canonicalFreshKey_fresh).pushWorkspace (halfKey ctx capacity)
      (.unsignedWord (capacity + 3)) (plusCtx ctx capacity).canonicalFreshKey_fresh

/-- Real source reads survive both actual allocations, including structural selectors. -/
lemma source_read (input : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx) :
    (pushed (capacity := capacity) store).read (refs input).input = store.read input := by
  unfold pushed refs
  rw [Store.read_pushWorkspace_underWorkspace, Store.read_pushWorkspace_underWorkspace]

/-- Both charged C+3-bit word cells are genuinely live around the whole consuming program. -/
lemma context_residentSpace :
    (context ctx capacity).residentSpace =
      SpacePool.ofShape (.unsignedWord (capacity + 3)) +
        (SpacePool.ofShape (.unsignedWord (capacity + 3)) + ctx.residentSpace) := by
  rw [RuntimeCtx.residentSpace_addWorkspace, RuntimeCtx.residentSpace_addWorkspace]

/-- Both cells are auxiliary runtime storage, independently of the point bank's quantum pads. -/
lemma context_auxiliarySpace :
    (context ctx capacity).auxiliarySpace =
      SpacePool.ofShape (.unsignedWord (capacity + 3)) +
        (SpacePool.ofShape (.unsignedWord (capacity + 3)) + ctx.auxiliarySpace) := by
  rw [RuntimeCtx.auxiliarySpace_addWorkspace, RuntimeCtx.auxiliarySpace_addWorkspace]

/-- Both actual classical cells retain the complete original ordered physical quantum wires. -/
lemma context_quantumWires (quantumCtx : RuntimeCtx .quantum) (capacity : Nat) :
    (context quantumCtx capacity).quantumLayout.wires = quantumCtx.quantumLayout.wires := rfl


variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}

/-- Original p internally supplies both exact constants after the two actual allocations. -/
lemma prepared_values (input : CInputRef caller (.unsignedWord capacity)) (store : Store caller)
    (allowAllocation : Bool := true) :
    (((Constants.prepareStep (model := model) (refs input) (pushed store)
        allowAllocation).1).read (ClassicalRoutines.CounterDispatch.readWord
          (refs input).plus)).toNat = (store.read input).toNat + 1 ∧
      (((Constants.prepareStep (model := model) (refs input) (pushed store)
        allowAllocation).1).read (ClassicalRoutines.CounterDispatch.readWord
          (refs input).half)).toNat = (store.read input).toNat / 2 + 1 := by
  have actual := Constants.prepare_values (model := model) (refs input) (refs_separate input)
    (pushed store) allowAllocation
  rw [source_read input store] at actual
  exact actual

/-- A fixed program consumes the actual constants between their paid preparation and cleanup. -/
def body (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity)) :
    Circuit model (context caller capacity) (context caller capacity) :=
  .seq (Constants.prepare (refs input)) (.seq program (Constants.cleanup (refs input)))

/-- Two genuine workspace nodes surround the complete fixed consuming program exactly once. -/
def code (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity)) :
    Circuit model caller caller :=
  .workspace caller (plusKey caller) (.unsignedWord (capacity + 3))
    caller.canonicalFreshKey_fresh
    (.workspace (plusCtx caller capacity) (halfKey caller capacity)
      (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh
      (body input program))

/-- Existing paid size/dispatch owns its controls inside the same two actual constant cells. -/
def dispatch (w : Nat) (input : CInputRef caller (.unsignedWord (w + 1)))
    (arms : Fin (w + 2) →
      Circuit model (context caller (w + 1)) (context caller (w + 1)) false) :
    Circuit model caller caller :=
  code input (ClassicalRoutines.CounterDispatch.Scope.code w (refs input).input arms)

/-- Both real pushes and pops surround actual complete CQ execution of the full consuming body. -/
lemma code_execute (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History)) :
    (code input program).execute environment Reference state =
      State.popWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
        caller.canonicalFreshKey_fresh
        (State.popWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
          (plusCtx caller capacity).canonicalFreshKey_fresh
          ((body input program).execute environment Reference
            ((state.pushWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
              caller.canonicalFreshKey_fresh).pushWorkspace (halfKey caller capacity)
                (.unsignedWord (capacity + 3))
                  (plusCtx caller capacity).canonicalFreshKey_fresh))) := rfl

/-- All real operations remain in chronological order on every complete program path. -/
lemma code_eventTrace (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (path : (code input program).Path) :
    (code input program).eventTrace path =
      (Constants.prepare (model := model) (refs input)).eventTrace path.1 ++
        (program.eventTrace path.2.1 ++
          (Constants.cleanup (model := model) (refs input)).eventTrace path.2.2) := rfl

/-- The four preparation and two cleanup operations are paid beside the entire consuming trace. -/
lemma code_classical_weight (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (path : (code input program).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((code input program).resourcePool path) =
      4 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (program.resourcePool path.2.1) + 2 := by
  rw [Circuit.resourcePool, code_eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_append, ResourcePool.weightedCount_add, ResourcePool.weightedCount_add,
    Constants.prepare_eventTrace, Constants.cleanup_eventTrace]
  simp only [Circuit.resourcePool, ResourcePool.weightedCount_ofList, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Resource.Event.classicalOperationWeight]
  omega

/-- Each actual path contains both allocated words in its genuine resident peak. -/
lemma code_resident_words_le_peak (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (path : (code input program).Path) :
    SpacePool.ofShape (.unsignedWord (capacity + 3)) +
        (SpacePool.ofShape (.unsignedWord (capacity + 3)) + caller.residentSpace) ≤
      (code input program).peakResidentSpace path := by
  rw [← context_residentSpace]
  unfold code at path ⊢
  rw [Circuit.peakResidentSpace_workspace, Circuit.peakResidentSpace_workspace]
  exact ((body input program).input_residentSpace_le_peak path).trans
    ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _))

/-- Both runtime words are charged auxiliary storage on every path, including invalid arms. -/
lemma code_auxiliary_words_le_peak (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit model (context caller capacity) (context caller capacity))
    (path : (code input program).Path) :
    SpacePool.ofShape (.unsignedWord (capacity + 3)) +
        (SpacePool.ofShape (.unsignedWord (capacity + 3)) + caller.auxiliarySpace) ≤
      (code input program).peakAuxiliarySpace path := by
  rw [← context_auxiliarySpace]
  unfold code at path ⊢
  rw [Circuit.peakAuxiliarySpace_workspace, Circuit.peakAuxiliarySpace_workspace]
  exact ((body input program).input_auxiliarySpace_le_peak path).trans
    ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _))


end

end Inversion.Runtime.Constants.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
