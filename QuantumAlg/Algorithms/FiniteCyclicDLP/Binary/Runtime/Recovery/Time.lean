/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Resources

/-! # The same actual selected recovery emits no quantum duration -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP
open OrderRecovery.Native

noncomputable section

private lemma selectedSlot_zeroTime {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat} (reads : RetryReads ctx countWidth)
    (slot : Nat) (body : Circuit model ctx ctx)
    (zero : ∀ path, body.quantumTime path = 0)
    (path : (selectedSlot reads slot body).Path) :
    (selectedSlot reads slot body).quantumTime path = 0 := by
  let compare := selectSlot (model := model) reads slot
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  let arms := Circuit.ifBit (activeInput reads) body idle
  have separated := Circuit.quantumTime_seq compare arms path.1 path.2
  have compareTime : compare.quantumTime path.1 = 0 := selectSlot_quantumTime reads slot path.1
  have armTime : arms.quantumTime path.2 = 0 := by
    generalize path.2 = choice
    cases choice with
    | inl taken => exact zero taken
    | inr ignored => exact Circuit.quantumTime_id (model := model) ctx ignored
  exact separated.trans (congrArg₂ Nat.add compareTime armTime)

private lemma selectedSampling_zeroTime {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat} (reads : RetryReads ctx countWidth)
    (capacity : Nat) (labels : Fin capacity → Nat) (body : Fin capacity → Circuit model ctx ctx)
    (zero : ∀ slot path, (body slot).quantumTime path = 0)
    (path : (selectedSampling reads capacity labels body).Path) :
    (selectedSampling reads capacity labels body).quantumTime path = 0 := by
  induction capacity with
  | zero => exact Circuit.quantumTime_id (model := model) ctx path
  | succ capacity ih =>
    let first := selectedSlot reads (labels 0) (body 0)
    let rest := selectedSampling reads capacity (fun slot => labels slot.succ)
      (fun slot => body slot.succ)
    exact (Circuit.quantumTime_seq first rest path.1 path.2).trans (congrArg₂ Nat.add
      (selectedSlot_zeroTime reads (labels 0) (body 0) (zero 0) path.1)
      (ih (fun slot => labels slot.succ) (fun slot => body slot.succ)
        (fun slot => zero slot.succ) path.2))

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => geometry.model G
local notation "t" => geometry.phaseWidth

private lemma recoverSampleChecks_zeroTime (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (refs : AttemptRefs ctx t)
    (path : (recoverSampleChecks inputs sample refs).Path) :
    (recoverSampleChecks inputs sample refs).quantumTime path = 0 := by
  let floor := floorIntoCells (model := m) inputs.order sample refs.inverseSuccess refs.candidate
    refs.reconstruction
  let checks := groupCheck (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) inputs.generator inputs.target
    (.storage refs.candidate.toCStorageRef) refs.powerEqualsTarget
  change floor.quantumTime path.1 + (checks.quantumTime path.2.1 + 0) = 0
  have first : floor.quantumTime path.1 = 0 := floorIntoCells_quantumTime _ _ _ _ _ path.1
  have second : checks.quantumTime path.2.1 = 0 := groupCheck_quantumTime _ _ _ _ path.2.1
  rw [first, second]

private lemma recoverSample_zeroTime (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (selection : FirstAccepted.Refs ctx t)
    (path : (recoverSample inputs sample selection).Path) :
    (recoverSample inputs sample selection).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold recoverSample withCells Circuit.quantumTime
  refine withCellsFrom_depth_le (model := m) (Transport.id ctx) _ _ Resource.Event.quantumDuration
    0 ?_ path
  intro inner cells distinct move separated selected
  let refs := attemptRefs cells
  let verify := recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs
  let selector : FirstAccepted.Inputs inner t :=
    ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
  let choose := FirstAccepted.circuit (model := m) selector (liftSelector selection move)
  change verify.quantumTime selected.1 + choose.quantumTime selected.2 ≤ 0
  have first : verify.quantumTime selected.1 = 0 :=
    recoverSampleChecks_zeroTime (liftInputs inputs move) (move.liftInput sample) refs selected.1
  have last := FirstAccepted.firstAccepted_depth (model := m) selector
    (liftSelector selection move) Resource.Event.quantumDuration selected.2
  simp only [Resource.Event.quantumDuration_classicalOperation, Nat.add_zero, ite_self] at last
  exact Nat.add_le_add first.le last.le

/-- The paid count, all actual checks and the final pack stay within the classical pipeline. -/
lemma recover_quantumTime {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (samples : Fin capacity → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (path : (recover inputs reads capacity samples output).Path) :
    (recover inputs reads capacity samples output).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold recover withCells Circuit.quantumTime
  refine withCellsFrom_depth_le (model := m) (Transport.id ctx) _ _ Resource.Event.quantumDuration
    0 ?_ path
  intro inner cells distinct move separated selected
  let selection := selectorRefs cells
  let rounds := fun slot : Fin capacity => recoverSample (liftInputs inputs move)
    (move.liftInput (samples slot)) selection
  let loop := selectedSampling (liftRetryReads reads move) capacity Fin.val rounds
  change loop.quantumTime selected.1 + 0 ≤ 0
  have duration : loop.quantumTime selected.1 = 0 :=
    selectedSampling_zeroTime (liftRetryReads reads move) capacity Fin.val rounds
      (fun slot path => recoverSample_zeroTime (liftInputs inputs move)
        (move.liftInput (samples slot)) selection path) selected.1
  rw [duration]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
