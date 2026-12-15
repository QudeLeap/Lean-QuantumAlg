/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Separate resident and auxiliary classical peaks without re-accounting the circuit body -/

namespace QuantumAlg.Circuit

private abbrev ClassicalOffset {kind : ProblemKind} (current base : RuntimeCtx kind) : Prop :=
  current.residentSpace .classicalBits + base.auxiliarySpace .classicalBits =
    current.auxiliarySpace .classicalBits + base.residentSpace .classicalBits

private lemma offset_refl {kind : ProblemKind} (ctx : RuntimeCtx kind) :
    ClassicalOffset ctx ctx := Nat.add_comm _ _

private lemma offset_trans {kind : ProblemKind} {current middle base : RuntimeCtx kind}
    (first : ClassicalOffset current middle) (second : ClassicalOffset middle base) :
    ClassicalOffset current base := by
  unfold ClassicalOffset at *
  omega

private lemma offset_retained {kind : ProblemKind} (ctx : RuntimeCtx kind) (key : StorageKey)
    (shape : CShape) (fresh : key ∉ ctx.keys) :
    ClassicalOffset (ctx.addRetained key shape fresh) ctx := by
  unfold ClassicalOffset
  simp only [RuntimeCtx.residentSpace_addRetained, RuntimeCtx.auxiliarySpace_addRetained,
    Pi.add_apply]
  omega

private lemma offset_workspace {kind : ProblemKind} (ctx : RuntimeCtx kind) (key : StorageKey)
    (shape : CShape) (fresh : key ∉ ctx.keys) :
    ClassicalOffset (ctx.addWorkspace key shape fresh) ctx := by
  unfold ClassicalOffset
  simp only [RuntimeCtx.residentSpace_addWorkspace, RuntimeCtx.auxiliarySpace_addWorkspace,
    Pi.add_apply]
  omega

private lemma offset_owned (ctx : RuntimeCtx .quantum) (key : StorageKey)
    {count : Nat} (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (separate : List.Disjoint layout.identities ctx.physicalIdx) :
    ClassicalOffset (ctx.addOwnedLayout key layout fresh separate) ctx := by
  unfold ClassicalOffset
  simp only [RuntimeCtx.residentSpace_addOwnedLayout, RuntimeCtx.auxiliarySpace_addOwnedLayout,
    Pi.add_apply]
  omega

private lemma offset_visited {model : ExecutionModel} {before after : RuntimeCtx model.kind}
    {allocates : Bool} (code : Circuit model before after allocates) :
    ∀ (path : code.Path) (current : RuntimeCtx model.kind), current ∈ code.visitedContexts path →
      ClassicalOffset current before := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ
  | embed | quantumLayoutView | parallelClassical | parallelQuantum =>
    intro _ current member
    cases List.mem_singleton.mp member
    exact offset_refl _
  | retain ctx key shape fresh =>
    intro _ current member
    change current ∈ [ctx, ctx.addRetained key shape fresh] at member
    rcases List.mem_cons.mp member with same | tail
    · cases same
      exact offset_refl _
    · rw [List.mem_singleton.mp tail]
      exact offset_retained ctx key shape fresh
  | prepareZero ctx key layout fresh separate =>
    intro _ current member
    change current ∈ [ctx, ctx.addOwnedLayout key layout fresh separate] at member
    rcases List.mem_cons.mp member with same | tail
    · cases same
      exact offset_refl _
    · rw [List.mem_singleton.mp tail]
      exact offset_owned ctx key layout fresh separate
  | seq first second firstIH secondIH =>
    intro path current member
    change current ∈ first.visitedContexts path.1 ++ second.visitedContexts path.2 at member
    rcases List.mem_append.mp member with left | right
    · exact firstIH path.1 current left
    · exact offset_trans (secondIH path.2 current right)
        (firstIH path.1 _ (first.output_mem_visitedContexts path.1))
  | ifBit _ _ _ firstIH secondIH
  | ifOutcome _ _ _ _ firstIH secondIH =>
    intro path current member
    cases path with
    | inl left => exact firstIH left current member
    | inr right => exact secondIH right current member
  | iterate count child childIH =>
    intro path current member
    change current ∈ _ ::
      (List.ofFn fun index : Fin count => child.visitedContexts (path index)).flatten at member
    rcases List.mem_cons.mp member with same | children
    · cases same
      exact offset_refl _
    · obtain ⟨contexts, chosen, present⟩ := List.mem_flatten.mp children
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp chosen
      exact childIH (path index) current present
  | workspace ctx key shape fresh body bodyIH =>
    intro path current member
    change current ∈ ctx :: body.visitedContexts path ++ [ctx] at member
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact offset_refl _
    · rcases List.mem_append.mp later with entered | exited
      · exact offset_trans (bodyIH path current entered) (offset_workspace ctx key shape fresh)
      · cases List.mem_singleton.mp exited
        exact offset_refl _

private lemma classical_peak_le {kind : ProblemKind}
    (projection : RuntimeCtx kind → SpacePool kind) (contexts : List (RuntimeCtx kind))
    (limit : Nat) (within : ∀ ctx ∈ contexts, projection ctx .classicalBits ≤ limit) :
    peak projection contexts .classicalBits ≤ limit := by
  induction contexts with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    exact Nat.max_le.mpr ⟨within head (.head tail),
      ih (fun ctx present => within ctx (.tail head present))⟩

/-- A resident allowance above the caller is also an auxiliary allowance above its own roles. -/
lemma peakAuxiliaryClassical_le_of_resident {model : ExecutionModel}
    {before after : RuntimeCtx model.kind} {allocates : Bool}
    (code : Circuit model before after allocates) (path : code.Path) (additional : Nat)
    (resident : code.peakResidentSpace path .classicalBits ≤ additional + before.residentSpace
      .classicalBits) :
    code.peakAuxiliarySpace path .classicalBits ≤ additional + before.auxiliarySpace
      .classicalBits := by
  apply classical_peak_le
  intro current visited
  have entry :=
    (code.residentSpace_le_peak_of_visited path current visited .classicalBits).trans resident
  have common := offset_visited code path current visited
  apply Nat.le_of_add_le_add_right (b := before.residentSpace .classicalBits)
  calc
    current.auxiliarySpace .classicalBits + before.residentSpace .classicalBits =
        current.residentSpace .classicalBits + before.auxiliarySpace .classicalBits :=
      common.symm
    _ ≤ (additional + before.residentSpace .classicalBits) + before.auxiliarySpace .classicalBits :=
      Nat.add_le_add_right entry _
    _ = (additional + before.auxiliarySpace .classicalBits) + before.residentSpace .classicalBits :=
      by
      ac_rfl

end QuantumAlg.Circuit
