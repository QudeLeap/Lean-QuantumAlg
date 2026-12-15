/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Program.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Slot.Frames

/-! # The actual stored modulus in a complete candidate slot -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateSlotMachine

open Execution ClassicalAlgorithms.Modular LatticeCandidateSlotFrames

noncomputable section

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def checkedPower (refs : Refs ctx coordinateWidth modulusWidth) : Circuit model ctx ctx :=
  (LatticeCandidatePowerMachine.runtimeInto refs.power).seq
    (LatticeCandidateSelector.candidateSelectorInto refs.selector)

private def checkedExponent (refs : Refs ctx coordinateWidth modulusWidth) :
    Circuit model ctx ctx :=
  (LatticeCandidateExponent.candidateExponentInto refs.exponent).seq (checkedPower refs)

private def checkedRange (refs : Refs ctx coordinateWidth modulusWidth) : Circuit model ctx ctx :=
  (LatticeNearTargetScale.scaleInto refs.nearTarget).seq (checkedExponent refs)

/-- Preserve the exact original slot instructions around the actual modulus load. -/
def runtimeInto (offset : NumberTheory.IntegerPoint3)
    (refs : Refs ctx coordinateWidth modulusWidth) : Circuit model ctx ctx :=
  (LatticeCandidateDistancePrefix.candidateDistancePrefixInto offset refs.distance).seq
    (checkedRange refs)

private def checkedPowerStep (refs : Refs ctx coordinateWidth modulusWidth) (store : Store ctx) :
    Store ctx × (checkedPower (model := model) refs).Path :=
  let power := LatticeCandidatePowerMachine.runtimeStep (model := model) refs.power store
  let select := LatticeCandidateSelector.selectorStep (model := model) refs.selector power.1
  (select.1, (power.2, select.2))

private def checkedExponentStep (refs : Refs ctx coordinateWidth modulusWidth)
    (store : Store ctx) : Store ctx × (checkedExponent (model := model) refs).Path :=
  let exponent := LatticeCandidateExponent.exponentStep (model := model) refs.exponent store
  let rest := checkedPowerStep (model := model) refs exponent.1
  (rest.1, (exponent.2, rest.2))

private def checkedRangeStep (refs : Refs ctx coordinateWidth modulusWidth) (store : Store ctx) :
    Store ctx × (checkedRange (model := model) refs).Path :=
  let distance := LatticeNearTargetScale.scaleStep (model := model) refs.nearTarget store
  let rest := checkedExponentStep (model := model) refs distance.1
  (rest.1, (distance.2, rest.2))

/-- The actual slot record retains offset, range, exponent, power and first-success paths. -/
def runtimeStep (offset : NumberTheory.IntegerPoint3)
    (refs : Refs ctx coordinateWidth modulusWidth) (store : Store ctx) :
    Store ctx × (runtimeInto (model := model) offset refs).Path :=
  let distance := LatticeCandidateDistancePrefix.prefixStep (model := model)
    offset refs.distance store
  let rest := checkedRangeStep (model := model) refs distance.1
  (rest.1, (distance.2, rest.2))

/-- All original stages and the real modulus power execute the chronological record. -/
lemma runtimeInto_execute (offset : NumberTheory.IntegerPoint3)
    (refs : Refs ctx coordinateWidth modulusWidth) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto offset refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) offset refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [runtimeInto, checkedRange, checkedExponent, checkedPower, Circuit.execute_seq,
    LatticeCandidateDistancePrefix.candidateDistancePrefixInto_execute,
    LatticeNearTargetScale.scaleInto_execute,
    LatticeCandidateExponent.candidateExponentInto_execute,
    LatticeCandidatePowerMachine.runtimeInto_execute,
    LatticeCandidateSelector.candidateSelectorInto_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The complete runtime slot preserves caller reads outside its actual write footprint. -/
lemma runtimeInto_callerFrame (offset : NumberTheory.IntegerPoint3)
    (refs : Refs ctx coordinateWidth modulusWidth) (before : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (avoids : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) offset refs before).1.read other = before.read other := by
  dsimp only [runtimeStep, checkedRangeStep, checkedExponentStep, checkedPowerStep]
  rw [candidateSelectorInto_callerFrame refs _ other avoids.selector,
    LatticeCandidatePowerMachine.runtimeInto_callerFrame (model := model)
      refs.power _ other (avoids.power .power (by trivial))
      (avoids.power .powerAccepted (by trivial)),
    candidateExponentInto_callerFrame refs _ other avoids.exponent,
    scaleInto_callerFrame refs _ other avoids.near,
    candidateDistancePrefixInto_callerFrame offset refs before other avoids.distance]

/-- The actual modulus survives the original prefix and yields exactly the old slot store. -/
lemma runtimeStep_store_agrees (spec : ModulusSpec modulusWidth)
    (offset : NumberTheory.IntegerPoint3)
    (refs : Refs ctx coordinateWidth modulusWidth) (separation : FrameSeparation refs)
    (before : Store ctx) (modulusValue : (before.read refs.power.modulus).toNat = spec.modulus) :
    (runtimeStep (model := model) offset refs before).1 =
      (candidateSlotStep (model := model) spec offset refs before).1 := by
  let distant := (LatticeCandidateDistancePrefix.prefixStep (model := model)
    offset refs.distance before).1
  let scaled := (LatticeNearTargetScale.scaleStep (model := model) refs.nearTarget distant).1
  let prepared := (LatticeCandidateExponent.exponentStep (model := model)
    refs.exponent scaled).1
  let modulus := refs.power.modulus
  have readback : prepared.read modulus = before.read modulus :=
    (candidateExponentInto_callerFrame refs scaled modulus
      (separation.externalAvoidsStage .modulus .exponent)).trans
      ((scaleInto_callerFrame refs distant modulus
        (separation.externalAvoidsStage .modulus .near)).trans
        (candidateDistancePrefixInto_callerFrame offset refs before modulus
          (separation.externalAvoidsStage .modulus .distance)))
  have agreement := LatticeCandidatePowerMachine.runtimeStep_store_agrees (model := model)
    spec refs.power prepared ((congrArg CShape.Value.toNat readback).trans modulusValue)
  change (LatticeCandidateSelector.selectorStep (model := model) refs.selector
    (LatticeCandidatePowerMachine.runtimeStep (model := model) refs.power prepared).1).1 =
    (LatticeCandidateSelector.selectorStep (model := model) refs.selector
      (LatticeCandidatePowerMachine.candidateStep (model := model) spec refs.power prepared).1).1
  rw [agreement]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateSlotMachine
