/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Components.Classical.FirstAccepted.Resources

/-! # Independent paid recovery envelope over native word operations and original services -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

private lemma instruction_operationWork {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    operationWork (BitWord.instruction (execution := model) op) path = 1 := by
  unfold operationWork Circuit.resourcePool
  rw [BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma workspace_operationWork_le {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (move : Transport ctx inner) → cells.TransportSeparated move → Circuit model inner inner)
    (limit : Nat)
    (bounded : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (move : Transport ctx inner)
      (apart : cells.TransportSeparated move) (path : (body cells distinct move apart).Path),
        operationWork (body cells distinct move apart) path ≤ limit)
    (path : (withCells ctx shapes body).Path) :
    operationWork (withCells ctx shapes body) path ≤ limit :=
  withCellsFrom_property (Transport.id ctx) shapes body
    (fun _ code => ∀ path, operationWork code path ≤ limit)
    (fun _ _ _ _ _ known => known) bounded path

private lemma seq_operationWork_le {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid) (next : Circuit model mid post) (path : (first.seq next).Path)
    {a b : Nat} (left : operationWork first path.1 ≤ a) (right : operationWork next path.2 ≤ b) :
    operationWork (first.seq next) path ≤ a + b :=
  (operationWork_seq first next path).trans_le (Nat.add_le_add left right)

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "n" => Geometry.orderWidth geometry
local notation "t" => Geometry.phaseWidth geometry

private def floorWorkLimit (geometry : Geometry) (G : Type u) [Group G] [Fintype G] : Nat :=
  ResourcePool.weightedCount operationWeight
    (floorOperationEnvelope (geometry.model G) (geometry.orderWidth + 1) geometry.phaseWidth)

private def firstAcceptedWorkLimit (geometry : Geometry) (G : Type u) [Group G] [Fintype G] : Nat :=
  ResourcePool.weightedCount operationWeight (FirstAccepted.nativeEnvelope (geometry.model G)
    geometry.phaseWidth)

private def recoveryAttemptWorkLimit (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    Nat := (floorWorkLimit geometry G + 2) + firstAcceptedWorkLimit geometry G

private lemma groupCheck_operationWork_zero {gates : GateModel} {oracles : OracleModel}
    {width : Nat}
    (generator target : CInputRef ctx (.finite (ClassicalFiniteGroupOracle.cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (bit : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target
      candidate bit).Path) :
    operationWork (groupCheck (gates := gates) (oracles := oracles) generator target candidate bit)
      path = 0 := by
  have pool := groupCheck_pool_le (gates := gates) (oracles := oracles) generator target
    candidate bit path
  apply Nat.eq_zero_of_le_zero
  exact (ResourcePool.weightedCount_mono operationWeight pool).trans_eq (by
    simp [resetEvent, operationEvent, compareEvent, operationWeight])

private lemma recovery_checks_work_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (refs : AttemptRefs ctx t)
    (path : (recoverSampleChecks inputs sample refs).Path) :
    operationWork (recoverSampleChecks inputs sample refs) path ≤ floorWorkLimit geometry G + 2
      := by
  let m := geometry.model G
  let floor := floorIntoCells (model := m) inputs.order sample refs.inverseSuccess refs.candidate
    refs.reconstruction
  let gates := AlgorithmGate.Ratio.model 1 (n + 1)
  let candidate := CInputRef.storage refs.candidate.toCStorageRef
  let group := groupCheck (gates := gates) (oracles := geometry.oracleModel) inputs.generator
    inputs.target candidate refs.powerEqualsTarget
  let raw := BitWord.instruction (execution := m) (rawAcceptanceOp refs)
  let selected := BitWord.instruction (execution := m) (candidateAcceptanceOp refs)
  have floorBound : operationWork floor path.1 ≤ floorWorkLimit geometry G :=
    ResourcePool.weightedCount_mono operationWeight (floorIntoCells_pool_le (model := m)
      inputs.order sample refs.inverseSuccess refs.candidate refs.reconstruction path.1)
  have groupZero : operationWork group path.2.1 = 0 :=
    groupCheck_operationWork_zero (gates := gates) (oracles := geometry.oracleModel)
      inputs.generator inputs.target candidate refs.powerEqualsTarget path.2.1
  have last : operationWork (raw.seq selected) path.2.2 ≤ 2 :=
    seq_operationWork_le raw selected path.2.2 (a := 1) (b := 1)
      (instruction_operationWork (model := m) (rawAcceptanceOp refs) path.2.2.1).le
      (instruction_operationWork (model := m) (candidateAcceptanceOp refs) path.2.2.2).le
  have tail := seq_operationWork_le group (raw.seq selected) path.2 groupZero.le last
  exact seq_operationWork_le floor (group.seq (raw.seq selected)) path floorBound tail

private lemma recoverSample_operationWork_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (selection : FirstAccepted.Refs ctx t)
    (path : (recoverSample inputs sample selection).Path) :
    operationWork (recoverSample inputs sample selection) path ≤ recoveryAttemptWorkLimit geometry G
      := by
  let m := geometry.model G
  unfold recoverSample
  refine workspace_operationWork_le (model := m) (attemptShapes t)
    (fun cells _ move _ =>
      let refs := attemptRefs cells
      (recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs).seq
        (FirstAccepted.circuit (model := m) ⟨.storage refs.acceptedCandidate.toCStorageRef,
          .storage refs.candidate.toCStorageRef⟩ (liftSelector selection move)))
    (recoveryAttemptWorkLimit geometry G) ?_ path
  intro inner cells distinct move apart chosen
  let refs := attemptRefs cells
  let checked := recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs
  let candidate : FirstAccepted.Inputs inner t :=
    ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
  let accept := FirstAccepted.circuit (model := m) candidate (liftSelector selection move)
  have first := recovery_checks_work_le (liftInputs inputs move) (move.liftInput sample)
    refs chosen.1
  have second : operationWork accept chosen.2 ≤ firstAcceptedWorkLimit geometry G :=
    ResourcePool.weightedCount_mono operationWeight
      (FirstAccepted.firstAccepted_pool_le (model := m) candidate (liftSelector selection move)
        chosen.2)
  exact seq_operationWork_le checked accept chosen first second

private def recoveryOperationLimit (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (countWidth slots : Nat) : Nat :=
  slots * (slotComparisonWork (geometry.model G) countWidth +
    recoveryAttemptWorkLimit geometry G) + 1

/-- Every actual recovery slot pays its comparison and selected word work, followed by the pack. -/
lemma recover_operationWork_le {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (slots : Nat)
    (samples : Fin slots → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (path : (recover inputs reads slots samples output).Path) :
    operationWork (recover inputs reads slots samples output) path ≤
      recoveryOperationLimit geometry G countWidth slots := by
  let m := geometry.model G
  unfold recover
  refine workspace_operationWork_le (model := m) (selectorShapes t)
    (fun cells _ move _ =>
      let selection := selectorRefs cells
      (selectedSampling (liftRetryReads reads move) slots Fin.val (fun slot =>
        recoverSample (liftInputs inputs move) (move.liftInput (samples slot)) selection)).seq
        (BitWord.instruction (execution := m) (selectionPack selection (move.liftWrite output))))
    (recoveryOperationLimit geometry G countWidth slots) ?_ path
  intro inner cells distinct move apart chosen
  let selection := selectorRefs cells
  let each (slot : Fin slots) := recoverSample (liftInputs inputs move)
    (move.liftInput (samples slot)) selection
  let run := selectedSampling (liftRetryReads reads move) slots Fin.val each
  let pack := selectionPack selection (move.liftWrite output)
  let write := BitWord.instruction (execution := m) pack
  have repeated := selectedSampling_operationWork_le (liftRetryReads reads move) slots Fin.val
    each (recoveryAttemptWorkLimit geometry G) (fun slot =>
      recoverSample_operationWork_le (liftInputs inputs move) (move.liftInput (samples slot))
        selection) chosen.1
  exact seq_operationWork_le run write chosen repeated
    (instruction_operationWork (model := m) pack chosen.2).le

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
