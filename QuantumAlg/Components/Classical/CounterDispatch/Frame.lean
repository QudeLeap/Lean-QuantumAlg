/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Correctness
import all QuantumAlg.Core.Execution.Context.Embedding.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace

/-!
# One actual frame protecting the three dispatch cells from a fixed child

The original payload remains the child's complete context, including its real
readable modulus input and all supplied banks. Only the new tag, candidate and
test cells are in the frame. Identity keys and wire placement plus the actual
entry permutation account for every caller cell; no independence is assumed.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

open Execution

abbrev tagKey {kind : ProblemKind} (ctx : RuntimeCtx kind) := ctx.canonicalFreshKey

abbrev tagCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  ctx.addWorkspace (tagKey ctx) (.unsignedWord width) ctx.canonicalFreshKey_fresh

abbrev counterKey {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  (tagCtx ctx width).canonicalFreshKey

abbrev counterCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  (tagCtx ctx width).addWorkspace (counterKey ctx width) (.unsignedWord width)
    (tagCtx ctx width).canonicalFreshKey_fresh

abbrev testKey {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  (counterCtx ctx width).canonicalFreshKey

abbrev context {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  (counterCtx ctx width).addWorkspace (testKey ctx width) .bit
    (counterCtx ctx width).canonicalFreshKey_fresh

lemma counter_ne_tag {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    counterKey ctx width ≠ tagKey ctx := by
  have fresh := (tagCtx ctx width).canonicalFreshKey_fresh
  change counterKey ctx width ∉ tagKey ctx :: ctx.keys at fresh
  intro same
  exact fresh (by rw [same]; exact List.mem_cons_self)

lemma test_ne_counter {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    testKey ctx width ≠ counterKey ctx width := by
  have fresh := (counterCtx ctx width).canonicalFreshKey_fresh
  change testKey ctx width ∉ counterKey ctx width :: tagKey ctx :: ctx.keys at fresh
  intro same
  exact fresh (by rw [same]; exact List.mem_cons_self)

lemma test_ne_tag {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    testKey ctx width ≠ tagKey ctx := by
  have fresh := (counterCtx ctx width).canonicalFreshKey_fresh
  change testKey ctx width ∉ counterKey ctx width :: tagKey ctx :: ctx.keys at fresh
  intro same
  exact fresh (by rw [same]; exact List.mem_cons_of_mem _ (List.mem_cons_self))

lemma counter_fresh {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    counterKey ctx width ∉ ctx.keys := by
  have fresh := (tagCtx ctx width).canonicalFreshKey_fresh
  change counterKey ctx width ∉ tagKey ctx :: ctx.keys at fresh
  intro present
  exact fresh (List.mem_cons_of_mem _ present)

lemma test_fresh {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    testKey ctx width ∉ ctx.keys := by
  have fresh := (counterCtx ctx width).canonicalFreshKey_fresh
  change testKey ctx width ∉ counterKey ctx width :: tagKey ctx :: ctx.keys at fresh
  intro present
  exact fresh (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present))

/-- The real three-cell complement, with exactly the roles and shapes live in the caller. -/
def controls {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) : RuntimeCtx kind :=
  let tagged := (RuntimeCtx.empty : RuntimeCtx kind).addWorkspace
    (tagKey ctx) (.unsignedWord width) (by simp [RuntimeCtx.keys])
  let counted := tagged.addWorkspace (counterKey ctx width) (.unsignedWord width) (by
    change counterKey ctx width ∉ [tagKey ctx]
    simpa only [List.mem_singleton] using counter_ne_tag ctx width)
  counted.addWorkspace (testKey ctx width) .bit (by
    change testKey ctx width ∉ [counterKey ctx width, tagKey ctx]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨test_ne_counter ctx width, test_ne_tag ctx width⟩)

private lemma controls_disjoint {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    RuntimeCtx.StorageDisjoint ctx (controls ctx width) := by
  constructor
  · apply (RuntimeCtx.keysDisjoint_iff_listDisjoint _ _).mpr
    change List.Disjoint ctx.keys [testKey ctx width, counterKey ctx width, tagKey ctx]
    apply List.disjoint_left.mpr
    intro key present selected
    rcases List.mem_cons.mp selected with same | rest
    · subst key
      exact test_fresh ctx width present
    · rcases List.mem_cons.mp rest with same | rest
      · subst key
        exact counter_fresh ctx width present
      · have same := List.mem_singleton.mp rest
        subst key
        exact ctx.canonicalFreshKey_fresh present
  · apply (RuntimeCtx.physicallyDisjoint_iff_listDisjoint _ _).mpr
    change List.Disjoint ctx.physicalIdx []
    exact List.disjoint_nil_right _

/-- One identity placement protects all three actual values jointly, not only their marginals. -/
def placement {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    ContextEmbedding ctx (context ctx width) where
  keys := Function.Embedding.refl _
  physical := Function.Embedding.refl _
  frame := controls ctx width
  separate := by
    rw [runtimeCtx_relabel_refl]
    exact controls_disjoint ctx width
  covers := by
    change ((ctx.relabel _ _).entries ++ (controls ctx width).entries).Perm
      ((controls ctx width).entries ++ ctx.entries)
    rw [runtimeCtx_relabel_refl]
    exact List.perm_append_comm

def tagRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (context ctx width) (.unsignedWord width) :=
  ((CWriteRef.workspaceHead ctx (tagKey ctx) (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).underWorkspace (counterKey ctx width) (.unsignedWord width)
      (tagCtx ctx width).canonicalFreshKey_fresh).underWorkspace (testKey ctx width) .bit
        (counterCtx ctx width).canonicalFreshKey_fresh

def counterRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (context ctx width) (.unsignedWord width) :=
  (CWriteRef.workspaceHead (tagCtx ctx width) (counterKey ctx width) (.unsignedWord width)
    (tagCtx ctx width).canonicalFreshKey_fresh).underWorkspace (testKey ctx width) .bit
      (counterCtx ctx width).canonicalFreshKey_fresh

def testRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (context ctx width) .bit :=
  CWriteRef.workspaceHead (counterCtx ctx width) (testKey ctx width) .bit
    (counterCtx ctx width).canonicalFreshKey_fresh

/-- Actual key identities discharge the native prefix's complete alias exclusions. -/
lemma separate {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    Separate (readWord (tagRef ctx width)) (counterRef ctx width) (testRef ctx width) := by
  constructor
  · change counterKey ctx width ∉ [tagKey ctx]
    simpa only [List.mem_singleton] using counter_ne_tag ctx width
  · change testKey ctx width ∉ [tagKey ctx]
    simpa only [List.mem_singleton] using test_ne_tag ctx width
  · change counterKey ctx width ≠ testKey ctx width
    exact (test_ne_counter ctx width).symm

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

/-- The original fixed child cannot name or write any of the three protected workspace cells. -/
def body (width : Nat) (arm : Circuit model ctx ctx false) :
    Circuit model (context ctx width) (context ctx width) false :=
  .embed (placement ctx width) arm

lemma body_eventTrace (width : Nat) (arm : Circuit model ctx ctx false) (path : arm.Path) :
    (body width arm).eventTrace path = arm.eventTrace path := rfl

lemma body_pool (width : Nat) (arm : Circuit model ctx ctx false) (path : arm.Path) :
    (body width arm).resourcePool path = arm.resourcePool path :=
  Circuit.resourcePool_embed (placement ctx width) arm path

open scoped Classical in
/-- All three control cells, old history and the reference survive in one complete observation. -/
lemma body_frameObservation (width : Nat) (arm : Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (context ctx width) Reference (model.HiddenState × History)) :
    ExecutionState.referenceObservation
      ((placement ctx width).split ((body width arm).execute environment Reference state))
      (fun record => (record.2.1, record.2.2.2.1)) =
      ((placement ctx width).split state).referenceObservation
        (fun record => (record.2.1, record.2.2.2)) :=
  Circuit.execute_embed_frameObservation (placement ctx width) arm environment Reference state

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame
