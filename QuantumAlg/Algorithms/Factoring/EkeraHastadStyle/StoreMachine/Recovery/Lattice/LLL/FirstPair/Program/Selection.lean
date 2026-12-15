/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FirstPair.Program.Layout

/-!
# Actual first-pair Lovasz selection

The actual comparison writes its Boolean result to the supplied register.
That stored result selects identity on a pass and the complete row swap on a
failure, in the same actual circuit interpreter.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFirstPairMachine

open ClassicalRoutines.NumberTheory.SignedWord
open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The actual passing arm keeps the basis; the failing arm exchanges the first two rows. -/
def selectArm {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) :
    CShape.Value .bit → Circuit model ctx ctx
  | .bit true => .id ctx
  | .bit false => LatticeSwap.pointSwap refs.basis.first refs.basis.second refs.swapScratch

/-- Actual store and path of the selected identity or nine-copy exchange. -/
def selectArmStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width)
    (flag : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (selectArm (model := model) refs flag).Path :=
  match flag with
  | .bit true => (store, ())
  | .bit false =>
      LatticeSwap.pointSwapStep (model := model)
        refs.basis.first refs.basis.second refs.swapScratch store

/-- Read the actual Lovasz bit before choosing the executed row-exchange arm. -/
def selectInto {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.lovasz.passes) (selectArm (model := model) refs (.bit true))
    (selectArm (model := model) refs (.bit false))

/-- The actual selected store and the complete fixed-arm path. -/
def selectStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (selectInto (model := model) refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.lovasz.passes)
    (selectArm (model := model) refs (.bit true)) (selectArm (model := model) refs (.bit false))
    (selectArmStep (model := model) refs (.bit true))
    (selectArmStep (model := model) refs (.bit false)) store

/-- The selected fixed arm returns the previous row-exchange result on the supplied Store. -/
lemma selectStep_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    (selectStep (model := model) refs store).1 =
      (selectArmStep (model := model) refs
        (store.read (writeInput refs.lovasz.passes)) store).1 := by
  rw [selectStep, Circuit.ifBitStoreRecord_store]
  cases store.read (writeInput refs.lovasz.passes) with
  | bit chosen => cases chosen <;> rfl

/-- The fixed-arm tag identifies the observed Lovász bit in the full actual path. -/
def selectPassed {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) :
    (selectInto (model := model) refs).Path → Bool
  | .inl _ => true
  | .inr _ => false

private lemma selectArm_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (flag : CShape.Value .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectArm (model := model) refs flag).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := selectArmStep (model := model) refs flag entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  cases flag with
  | bit flag =>
    cases flag
    · exact LatticeSwap.pointSwap_execute _ _ _ Reference state
    · refine (Circuit.execute_id_mapClassical (environment := environment) Reference state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Full actual selection uses the stored flag and preserves complete quantum-reference blocks. -/
lemma selectInto_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectInto (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := selectStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_ifBitStoreRecord (writeInput refs.lovasz.passes)
    (selectArm (model := model) refs (.bit true)) (selectArm (model := model) refs (.bit false))
    environment (selectArmStep (model := model) refs (.bit true))
    (selectArmStep (model := model) refs (.bit false))
    (fun reference {_} _ current => selectArm_execute refs (.bit true) reference current)
    (fun reference {_} _ current => selectArm_execute refs (.bit false) reference current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Compute the actual first Lovasz decision and then execute its stored selection. -/
def lovaszBranchInto {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (LatticeLovasz.firstLovaszInto (model := model) refs.metric refs.lovasz)
    (selectInto (model := model) refs)

/-- The actual compared store feeds the actual row-selection branch. -/
def lovaszBranchStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (lovaszBranchInto (model := model) refs).Path :=
  let compared := ClassicalRoutines.Comparison.Doubled.executionStep (model := model)
    (LatticeLovasz.firstComparisonRefs refs.metric refs.lovasz) store
  let selected := selectStep (model := model) refs compared.1
  (selected.1, (compared.2, selected.2))

/-- The actual decision and selection compose chronologically in the full interpreter. -/
lemma lovaszBranchInto_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (lovaszBranchInto (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := lovaszBranchStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment)
    (LatticeLovasz.firstLovaszInto (model := model) refs.metric refs.lovasz)
    (selectInto (model := model) refs)
    (fun before =>
      let actual := ClassicalRoutines.Comparison.Doubled.executionStep (model := model)
        (LatticeLovasz.firstComparisonRefs refs.metric refs.lovasz) before.1
      ((actual.1, before.2), actual.2))
    (fun before =>
      let actual := selectStep (model := model) refs before.1
      ((actual.1, before.2), actual.2))
    (fun reference _history _ current =>
      LatticeLovasz.firstLovaszInto_execute refs.metric refs.lovasz reference current)
    (fun reference _history _ current => selectInto_execute refs reference current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFirstPairMachine
