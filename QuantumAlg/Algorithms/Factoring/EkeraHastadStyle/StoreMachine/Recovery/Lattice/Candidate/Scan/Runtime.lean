/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Initialized
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Slot.Runtime

/-! # Original canonical candidate scan with the actual stored modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan

open Execution ClassicalAlgorithms.Modular LatticeCandidateSlotFrames

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

/-- Each slot in the original order pays for its stored-modulus operation. -/
def runtimeOffsets (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    List NumberTheory.IntegerPoint3 → Circuit model ctx ctx
  | [] => .id ctx
  | offset :: tail => (LatticeCandidateSlotMachine.runtimeInto offset refs).seq
      (runtimeOffsets refs tail)

/-- Full chronological path and store for the actual finite scan. -/
def runtimeOffsetsStep
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    (items : List NumberTheory.IntegerPoint3) → Store ctx →
      Store ctx × (runtimeOffsets (model := model) refs items).Path
  | [], store => (store, ())
  | offset :: tail, store =>
      let first := LatticeCandidateSlotMachine.runtimeStep (model := model) offset refs store
      let rest := runtimeOffsetsStep refs tail first.1
      (rest.1, (first.2, rest.2))

private lemma runtimeOffsets_execute
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (items : List NumberTheory.IntegerPoint3) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeOffsets refs items).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeOffsetsStep (model := model) refs items entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  induction items generalizing Reference History with
  | nil =>
    refine (Circuit.execute_id_mapClassical (environment := environment) Reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  | cons offset tail previous =>
    refine (Circuit.execute_seq_mapClassical (environment := environment)
      (LatticeCandidateSlotMachine.runtimeInto offset refs) (runtimeOffsets refs tail)
      (fun before =>
        let actual := LatticeCandidateSlotMachine.runtimeStep (model := model) offset refs before.1
        ((actual.1, before.2), actual.2))
      (fun before =>
        let actual := runtimeOffsetsStep (model := model) refs tail before.1
        ((actual.1, before.2), actual.2))
      (fun reference _history _ current =>
        LatticeCandidateSlotMachine.runtimeInto_execute offset refs reference current)
      (fun reference _history _ current => previous (Reference := reference) current)
      Reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma runtimeOffsets_callerFrame
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (items : List NumberTheory.IntegerPoint3) (before : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeOffsetsStep (model := model) refs items before).1.read other = before.read other := by
  induction items generalizing before with
  | nil => rfl
  | cons offset tail previous =>
    exact (previous _).trans
      (LatticeCandidateSlotMachine.runtimeInto_callerFrame offset refs before other free)

private lemma runtimeOffsets_store_agrees (spec : ModulusSpec modulusWidth)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (separation : FrameSeparation refs) (items : List NumberTheory.IntegerPoint3)
    (before : Store ctx) (stored : (before.read refs.power.modulus).toNat = spec.modulus) :
    (runtimeOffsetsStep (model := model) refs items before).1 =
      (scanOffsetsStep (model := model) spec refs items before).1 := by
  induction items generalizing before with
  | nil => rfl
  | cons offset tail previous =>
    have same := LatticeCandidateSlotMachine.runtimeStep_store_agrees (model := model)
      spec offset refs separation before stored
    have keeps := candidateSlotInto_external_frame (model := model) spec offset refs
      separation before .modulus
    change (runtimeOffsetsStep (model := model) refs tail
      (LatticeCandidateSlotMachine.runtimeStep (model := model) offset refs before).1).1 =
      (scanOffsetsStep (model := model) spec refs tail
        (LatticeCandidateSlotMachine.candidateSlotStep (model := model)
          spec offset refs before).1).1
    rw [same]
    exact previous _ ((congrArg CShape.Value.toNat keeps).trans stored)

/-- The full original offset order executes with an actual stored modulus in every slot. -/
def runtimeInto (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    Circuit model ctx ctx :=
  runtimeOffsets refs offsets.toList

/-- Keep the entire actual canonical scan folded for downstream elaboration. -/
@[irreducible] def runtimeStep
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) refs).Path :=
  runtimeOffsetsStep refs offsets.toList before

lemma runtimeInto_execute
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  unfold runtimeStep
  exact runtimeOffsets_execute refs offsets.toList Reference state

lemma runtimeInto_callerFrame
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) (before : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) refs before).1.read other = before.read other := by
  unfold runtimeStep
  exact runtimeOffsets_callerFrame refs offsets.toList before other free

lemma runtimeStep_store_agrees (spec : ModulusSpec modulusWidth)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (separation : FrameSeparation refs) (before : Store ctx)
    (stored : (before.read refs.power.modulus).toNat = spec.modulus) :
    (runtimeStep (model := model) refs before).1 =
      (scanStep (model := model) spec refs before).1 := by
  unfold runtimeStep scanStep
  exact runtimeOffsets_store_agrees spec refs separation offsets.toList before stored

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScanInitialized

open Execution LatticeCandidateSlotFrames

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

/-- Clear the original latch before the actual stored-modulus scan. -/
def runtimeInto (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    Circuit model ctx ctx :=
  (LatticeCandidateSelectorInit.clearAcceptedInto refs.selector.selection).seq
    (LatticeCandidateScan.runtimeInto refs)

/-- The initialized actual scan records the reset and all original slots. -/
def runtimeStep (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (before : Store ctx) : Store ctx × (runtimeInto (model := model) refs).Path :=
  Circuit.sequenceStoreRecord
    (LatticeCandidateSelectorInit.clearAcceptedInto refs.selector.selection)
    (LatticeCandidateScan.runtimeInto refs)
    (LatticeCandidateSelectorInit.clearStep refs.selector.selection)
    (LatticeCandidateScan.runtimeStep refs) before

lemma runtimeInto_execute
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeCandidateSelectorInit.clearAcceptedInto_execute refs.selector.selection)
    (LatticeCandidateScan.runtimeInto_execute refs) Reference state

lemma runtimeInto_callerFrame
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) (before : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (LatticeCandidateScan.runtimeInto_callerFrame refs _ other free).trans
    (LatticeCandidateSelectorInit.clearAcceptedInto_callerFrame refs.selector.selection before
      other (free.selector (.selection .accepted) (by trivial)))

lemma runtimeStep_store_agrees {N m ell : Nat} (input : Input N)
    (refs : LatticeCandidateSlotMachine.Refs ctx
      (RSA.ShortLogWidths.coordinateWidth N m ell) (modulusBits N))
    (separation : FrameSeparation refs) (before : Store ctx)
    (stored : (before.read refs.power.modulus).toNat = N) :
    (runtimeStep (model := model) refs before).1 =
      (initializedStep (model := model) input refs before).1 := by
  let cleared :=
    (LatticeCandidateSelectorInit.clearStep (model := model) refs.selector.selection before).1
  have modulus := LatticeCandidateSelectorInit.clearAcceptedInto_callerFrame
    refs.selector.selection before refs.power.modulus
    (separation.externalAvoids .modulus (.selection .accepted))
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, initializedStep_store]
  exact LatticeCandidateScan.runtimeStep_store_agrees
    (LatticeCandidateModularSetup.modulusSpec input) refs separation cleared
    ((congrArg CShape.Value.toNat modulus).trans stored)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScanInitialized
