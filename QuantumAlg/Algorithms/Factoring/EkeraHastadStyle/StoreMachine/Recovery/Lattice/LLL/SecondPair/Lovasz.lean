/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.SecondPair.Lovasz.Layout

/-!
# Actual second-pair Lovasz selection

The actual comparison writes its Boolean result to the supplied register.
That stored result selects identity on a pass and the complete row swap on a
failure, in the same actual circuit interpreter.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeSecondLovaszBranch

open ClassicalRoutines.NumberTheory.SignedWord
open LatticeArithmetic (writeInput)
open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- A pass keeps the basis; a failure exchanges the second and third rows. -/
def selectArm (refs : Refs ctx width) : CShape.Value .bit → Circuit model ctx ctx
  | .bit true => .id ctx
  | .bit false => LatticeSwap.pointSwap refs.basis.second refs.basis.third refs.swapScratch

/-- Actual store and path of the selected identity or nine-copy exchange. -/
def selectArmStep (refs : Refs ctx width) (flag : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (selectArm refs flag).Path :=
  match flag with
  | .bit true => (store, ())
  | .bit false => LatticeSwap.pointSwapStep (model := model)
      refs.basis.second refs.basis.third refs.swapScratch store

/-- Read the actual Lovasz bit before choosing the executed row-exchange arm. -/
def selectInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.lovasz.passes) (selectArm refs (.bit true)) (selectArm refs (.bit false))

/-- The actual selected store and the complete fixed-arm path. -/
def selectStep (refs : Refs ctx width) (store : Store ctx) : Store ctx × (selectInto refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.lovasz.passes)
    (selectArm refs (.bit true)) (selectArm refs (.bit false))
    (selectArmStep refs (.bit true)) (selectArmStep refs (.bit false)) store

/-- The selected fixed arm returns the previous row-exchange result on the supplied Store. -/
lemma selectStep_store (refs : Refs ctx width) (store : Store ctx) :
    (selectStep (model := model) refs store).1 =
      (selectArmStep refs (store.read (writeInput refs.lovasz.passes)) store).1 := by
  rw [selectStep, Circuit.ifBitStoreRecord_store]
  cases store.read (writeInput refs.lovasz.passes) with
  | bit chosen => cases chosen <;> rfl

/-- The fixed-arm tag identifies the observed Lovász bit in the full actual path. -/
def selectPassed (refs : Refs ctx width) : (selectInto (model := model) refs).Path → Bool
  | .inl _ => true
  | .inr _ => false

private lemma selectArm_execute (refs : Refs ctx width) (flag : CShape.Value .bit)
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
lemma selectInto_execute (refs : Refs ctx width) (Reference : Register)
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

/-- Compute the actual second Lovasz decision and then execute its stored selection. -/
def branchInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (LatticeLovasz.secondLovaszInto refs.lovasz) (selectInto refs)

/-- The actual compared store feeds the actual row-selection branch. -/
def branchStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (branchInto refs).Path :=
  let compared := ClassicalRoutines.Comparison.Doubled.executionStep (model := model)
    (LatticeLovasz.secondComparisonRefs refs.lovasz) store
  let selected := selectStep (model := model) refs compared.1
  (selected.1, (compared.2, selected.2))

/-- The actual decision and selection compose chronologically in the full interpreter. -/
lemma branchInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (branchInto (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := branchStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment)
    (LatticeLovasz.secondLovaszInto (model := model) refs.lovasz)
    (selectInto (model := model) refs)
    (fun before =>
      let actual := ClassicalRoutines.Comparison.Doubled.executionStep (model := model)
        (LatticeLovasz.secondComparisonRefs refs.lovasz) before.1
      ((actual.1, before.2), actual.2))
    (fun before =>
      let actual := selectStep (model := model) refs before.1
      ((actual.1, before.2), actual.2))
    (fun reference _history _ current =>
      LatticeLovasz.secondLovaszInto_execute refs.lovasz reference current)
    (fun reference _history _ current => selectInto_execute refs reference current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeSecondLovaszBranch
