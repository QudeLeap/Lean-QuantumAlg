/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Record
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Execution
import all QuantumAlg.Core.Execution.Classical.Composition

/-! # Complete actual CQ execution, original reads, Reference and chronological Paths -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
noncomputable section
open Execution ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Multiplication.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq
variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma canonical_read :
    (canonicalRead (ctx := ctx) (width := width)) = Native.decisionRead canonical := rfl

private lemma canonical_fresh {shape : CShape} (ref : CInputRef ctx shape) :
    (canonical (ctx := ctx) (width := width)).key ∉
      (input (width := width) ref).storageKeys := by
  change ctx.canonicalFreshKey ∉
    (Prepared.under (Row.underWeight ref width) width).storageKeys
  unfold Prepared.under Row.underWeight
  rw [CInputRef.storageKeys_underWorkspace, CInputRef.storageKeys_underWorkspace]
  exact Row.row_weight_fresh ref

lemma ctx_wires : (Ctx ctx width).quantumWires = ctx.quantumWires := rfl

lemma input_entered (store : Store ctx) {shape : CShape} (ref : CInputRef ctx shape) :
    (entered (width := width) store).read (input ref) = store.read ref := by
  unfold entered input Prepared.entered Prepared.under Row.entered Row.underWeight
  rw [Store.read_pushWorkspace_underWorkspace, Store.read_pushWorkspace_underWorkspace,
    Store.read_pushWorkspace_underWorkspace]

lemma body_execute (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Ctx ctx width) Reference (Model.HiddenState × History)) :
    (body base modulus).execute environment Reference state = state.mapClassical (fun entry =>
      let next := record base modulus environment (entry.1, entry.2.1)
      (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  refine (Circuit.execute_seq_mapClassical (model := Model) (ctx := Ctx ctx width) environment
    (Reduce.Native.reduceWord (model := Model) (ctx := Ctx ctx width)
      (sourceWidth := width) (width := width) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)))
    (Native.Shared.withCheckedInverse (model := Model) (ctx := Ctx ctx width) (width := width)
      (canonicalRead (ctx := ctx) (width := width)) (input modulus)
      (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)))
    (fun before : Store (Ctx ctx width) × Model.HiddenState =>
      let first := reduced base modulus before.1
      ((first.1, before.2), first.2))
    (Native.Shared.One.record (model := Model) (ctx := Ctx ctx width) (width := width)
      (canonicalRead (ctx := ctx) (width := width)) (input modulus)
      (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)) environment)
    (fun reference _ _ state => Reduce.Native.reduceWord_execute (model := Model) (ctx := Ctx
      ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)) reference state)
    (Native.Shared.One.record_execute (model := Model) (ctx := Ctx ctx width) (width := width)
      (canonicalRead (ctx := ctx) (width := width)) (input
      modulus) (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))
      environment)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

lemma reduced_modulus (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store (Ctx ctx width)) :
    (reduced base modulus store).1.read (input modulus) = store.read (input modulus) :=
  Reduce.Native.reduceWord_read_other (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus) (canonical (ctx :=
      ctx) (width := width)) (input modulus)
    (canonical_fresh modulus) store

lemma status_execute (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (InvCtx ctx width) Reference (Model.HiddenState × History)) :
    (statusCode base modulus).execute environment Reference state = state.mapClassical (fun entry =>
      let next := statusRecord base modulus environment (entry.1, entry.2.1)
      (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  refine (Circuit.execute_workspaceRecord (model := Model) (ctx := InvCtx ctx width)
    environment (InvCtx ctx width).canonicalFreshKey .bit (InvCtx ctx width).canonicalFreshKey_fresh
    (body base modulus) (record base modulus environment)
    (body_execute base modulus environment) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

lemma inverse_execute (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (WordCtx ctx width) Reference (Model.HiddenState × History)) :
    (inverseCode base modulus).execute environment Reference state = state.mapClassical (fun
      entry =>
      let next := inverseRecord base modulus environment (entry.1, entry.2.1)
      (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  refine (Circuit.execute_workspaceRecord (model := Model) (ctx := WordCtx ctx width)
    environment (WordCtx ctx width).canonicalFreshKey (.unsignedWord width) (WordCtx ctx
      width).canonicalFreshKey_fresh
    (statusCode base modulus) (statusRecord base modulus environment)
    (status_execute base modulus environment) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

lemma program_execute (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (ctx) Reference (Model.HiddenState × History)) :
    (scopedProgram base modulus).execute environment Reference state = state.mapClassical (fun
      entry =>
      let next := programRecord base modulus environment (entry.1, entry.2.1)
      (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  refine (Circuit.execute_workspaceRecord (model := Model) (ctx := ctx)
    environment (ctx).canonicalFreshKey (.unsignedWord width) (ctx).canonicalFreshKey_fresh
    (inverseCode base modulus) (inverseRecord base modulus environment)
    (inverse_execute base modulus environment) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

lemma scopedProgram_eq (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    scopedProgram base modulus = program base modulus := rfl

lemma scoped_path (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (before : Store ctx × Model.HiddenState) :
    (programRecord base modulus environment before).2 =
      (record base modulus environment (entered before.1, before.2)).2 := rfl

/-- Original caller cells survive both actual producer phases with their complete values. -/
lemma record_input_read (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (before : Store (Ctx ctx width) × Model.HiddenState) {shape : CShape}
    (observed : CInputRef ctx shape) :
    (record base modulus environment before).1.1.read (input observed) =
      before.1.read (input observed) := by
  have last := Native.Shared.One.record_frame (model := Model) (ctx := Ctx ctx width)
    (canonicalRead (ctx := ctx) (width := width)) (input modulus)
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)) environment
    ((reduced base modulus before.1).1, before.2) (input observed)
    (Prepared.status_fresh (width := width) (Row.underWeight observed width))
    (Prepared.inverse_fresh (width := width) (Row.underWeight observed width))
  have first := Reduce.Native.reduceWord_read_other (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width)) (input observed)
    (canonical_fresh observed) before.1
  exact last.trans first

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
