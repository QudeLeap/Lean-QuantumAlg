/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.RoundedDiv
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FirstPair.Program.Selection
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.SecondPair.Lovasz
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FixedFuel.Program

/-!
# Independent native instruction formulas for fixed-fuel LLL

The formulas use only the original word width and Boolean decisions. Reading
these decisions from a circuit path then recovers that path's exact ordered
native events, including phase writes and the six-entry Gram refresh.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedFuelMachine

open Execution
open ClassicalRoutines.NumberTheory.SignedWord

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Complete decision data for one terminal, first-pair, or second-pair iteration. -/
inductive StepDecisions where
  | done
  | first (magnitude correction restore pairPasses advance : Bool)
  | second (magnitude32 correction32 restore32 magnitude31 correction31 restore31
      pairPasses finish : Bool)

/-- The first phase writes its latch only when its recorded decision requests an advance. -/
def firstAdvanceTrace (advance : Bool) : List (Resource.Event model) :=
  if advance then LatticePhaseControl.transitionTrace (model := model) .firstPass else []

/-- The second phase always writes its selected finish or restart latch. -/
def secondAdvanceTrace (finish : Bool) : List (Resource.Event model) :=
  LatticePhaseControl.transitionTrace (model := model)
    (if finish then .secondPass else .secondFail)

/-- Independent original instruction formula for each complete phase and its recorded decisions. -/
def stepTrace (width : Nat) : StepDecisions → List (Resource.Event model)
  | .done => []
  | .first magnitude correction restore pairPasses advance =>
      LatticeFirstPairMachine.firstPairTrace (model := model) width magnitude correction
        restore pairPasses ++
        (firstAdvanceTrace advance ++ LatticeMetricMachine.gramTrace (model := model) width)
  | .second magnitude32 correction32 restore32 magnitude31 correction31 restore31 pairPasses
    finish =>
      LatticeSecondPairFullMachine.secondPairTrace (model := model) width magnitude32
        correction32 restore32 magnitude31 correction31 restore31 pairPasses ++
          (secondAdvanceTrace finish ++ LatticeMetricMachine.gramTrace (model := model) width)

private def advanceFlag {positive negative : Type} : positive ⊕ negative → Bool
  | .inl _ => true
  | .inr _ => false

/-- Read only the Boolean decisions recorded by an actual first-driver path. -/
def firstDecisions (refs : Refs ctx width)
    (path : (firstStepInto (model := model) refs).Path) : StepDecisions :=
  let pair := path.1
  .first
    (RoundedDiv.bodyMagnitudeNegative refs.first.division pair.1.1)
    (RoundedDiv.bodyCorrectionNegative refs.first.division pair.1.1)
    (RoundedDiv.bodyRestoreNegative refs.first.division pair.1.1)
    (LatticeFirstPairMachine.selectPassed refs.first pair.2.2) (advanceFlag path.2.1)

/-- Read only the Boolean decisions recorded by an actual second-driver path. -/
def secondDecisions (refs : Refs ctx width)
    (path : (secondStepInto (model := model) refs).Path) : StepDecisions :=
  let pair := path.1
  .second
    (RoundedDiv.bodyMagnitudeNegative refs.second.machine.division32 pair.1.1.2.1)
    (RoundedDiv.bodyCorrectionNegative refs.second.machine.division32 pair.1.1.2.1)
    (RoundedDiv.bodyRestoreNegative refs.second.machine.division32 pair.1.1.2.1)
    (RoundedDiv.bodyMagnitudeNegative refs.second.post.machine.division31 pair.1.2.2.1)
    (RoundedDiv.bodyCorrectionNegative refs.second.post.machine.division31 pair.1.2.2.1)
    (RoundedDiv.bodyRestoreNegative refs.second.post.machine.division31 pair.1.2.2.1)
    (LatticeSecondLovaszBranch.selectPassed refs.second.branch pair.2.2.2.2)
    (advanceFlag path.2.1)

/-- Read the recorded pair-selection bit before its corresponding actual driver decisions. -/
def nonDoneDecisions (refs : Refs ctx width)
    (path : (nonDoneStepInto (model := model) refs).Path) : StepDecisions :=
  match path with
  | .inl selected => secondDecisions refs selected
  | .inr selected => firstDecisions refs selected

/-- Read the recorded terminal bit before any nonterminal driver decisions. -/
def stepDecisions (refs : Refs ctx width)
    (path : (stepInto (model := model) refs).Path) : StepDecisions :=
  match path with
  | .inl _ => .done
  | .inr selected => nonDoneDecisions refs selected

/-- Independent chronological concatenation of the fixed number of original step formulas. -/
def fixedFuelTrace (fuel width : Nat) (decisions : Fin fuel → StepDecisions) :
    List (Resource.Event model) :=
  (List.ofFn (fun index => stepTrace width (decisions index))).flatten

/-- Actual first-phase latch events equal their independent conditional-write formula. -/
lemma firstAdvanceInto_events (refs : Refs ctx width)
    (path : (firstAdvanceInto (model := model) refs).Path) :
    (firstAdvanceInto (model := model) refs).eventTrace path =
      firstAdvanceTrace (advanceFlag path) := by
  cases path with
  | inl path => exact LatticePhaseControl.transitionInto_events refs.machine .firstPass path
  | inr _ => rfl

/-- Actual second-phase latch events equal their independent selected-write formula. -/
lemma secondAdvanceInto_events (refs : Refs ctx width)
    (path : (secondAdvanceInto (model := model) refs).Path) :
    (secondAdvanceInto (model := model) refs).eventTrace path =
      secondAdvanceTrace (advanceFlag path) := by
  cases path with
  | inl path => exact LatticePhaseControl.transitionInto_events refs.machine .secondPass path
  | inr path => exact LatticePhaseControl.transitionInto_events refs.machine .secondFail path

/-- The complete actual first driver emits the independent formula at its recorded decisions. -/
lemma firstStepInto_events (refs : Refs ctx width)
    (path : (firstStepInto (model := model) refs).Path) :
    (firstStepInto (model := model) refs).eventTrace path =
      stepTrace width (firstDecisions refs path) := by
  change _ ++ (_ ++ _) = _
  rw [LatticeFirstPairMachine.firstPairInto_events, firstAdvanceInto_events,
    LatticeMetricMachine.refreshInto_events]
  rfl

/-- The complete actual second driver emits the independent formula at its recorded decisions. -/
lemma secondStepInto_events (refs : Refs ctx width)
    (path : (secondStepInto (model := model) refs).Path) :
    (secondStepInto (model := model) refs).eventTrace path =
      stepTrace width (secondDecisions refs path) := by
  change _ ++ (_ ++ _) = _
  rw [LatticeSecondPairFullMachine.secondPairInto_events, secondAdvanceInto_events,
    LatticeMetricMachine.refreshInto_events]
  rfl

/-- The actual selected nonterminal arm emits its corresponding independent step formula. -/
lemma nonDoneStepInto_events (refs : Refs ctx width)
    (path : (nonDoneStepInto (model := model) refs).Path) :
    (nonDoneStepInto (model := model) refs).eventTrace path =
      stepTrace width (nonDoneDecisions refs path) := by
  cases path with
  | inl path => exact secondStepInto_events refs path
  | inr path => exact firstStepInto_events refs path

/-- Every actual iteration emits exactly the independent formula at its recorded decisions. -/
lemma stepInto_events (refs : Refs ctx width)
    (path : (stepInto (model := model) refs).Path) :
    (stepInto (model := model) refs).eventTrace path =
      stepTrace width (stepDecisions refs path) := by
  cases path with
  | inl _ => rfl
  | inr path => exact nonDoneStepInto_events refs path

/-- Native multiplicities of one actual iteration come from the independent instruction formula. -/
lemma stepInto_resourcePool (refs : Refs ctx width)
    (path : (stepInto (model := model) refs).Path) :
    (stepInto (model := model) refs).resourcePool path =
      ResourcePool.ofList (stepTrace width (stepDecisions refs path)) :=
  congrArg ResourcePool.ofList (stepInto_events refs path)

/-- Every actual run emits chronological independent step formulas at its own decisions. -/
lemma fixedFuelInto_events (fuel : Nat) (refs : Refs ctx width)
    (path : (fixedFuelInto (model := model) fuel refs).Path) :
    (fixedFuelInto (model := model) fuel refs).eventTrace path =
      fixedFuelTrace fuel width (fun index => stepDecisions refs (path index)) := by
  change (List.ofFn (fun index : Fin fuel =>
    (stepInto (model := model) refs).eventTrace (path index))).flatten = _
  simp only [stepInto_events, fixedFuelTrace]

/-- The actual complete resource pool equals the independently specified native multiplicities. -/
lemma fixedFuelInto_resourcePool (fuel : Nat) (refs : Refs ctx width)
    (path : (fixedFuelInto (model := model) fuel refs).Path) :
    (fixedFuelInto (model := model) fuel refs).resourcePool path = ResourcePool.ofList
      (fixedFuelTrace fuel width (fun index => stepDecisions refs (path index))) :=
  congrArg ResourcePool.ofList (fixedFuelInto_events fuel refs path)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedFuelMachine
