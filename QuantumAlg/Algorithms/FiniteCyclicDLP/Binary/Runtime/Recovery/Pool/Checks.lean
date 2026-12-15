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
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources

/-! # Independent native event budgets for paid finite-cyclic recovery -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "native" => Geometry.model geometry G
local notation "n" => geometry.orderWidth
local notation "t" => geometry.phaseWidth

private def operationPool (model : ExecutionModel) [BitWord.Selected model]
    (label : Resource.ClassicalOpLabel) : ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    label))

private lemma instruction_pool_eq {model : ExecutionModel} [BitWord.Selected model]
    {localCtx : RuntimeCtx model.kind} {input output : CShape}
    (op : ClassicalOp input output localCtx localCtx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    (BitWord.instruction (execution := model) op).resourcePool path =
      operationPool model op.label := by
  rw [Circuit.resourcePool, BitWord.bitWord_instruction_eventTrace]
  rfl

private def groupCheckPool (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    ResourcePool (geometry.model G) :=
  ResourcePool.singleton (.classicalQuery (model := geometry.model G) .reset) +
    geometry.phaseWidth • ResourcePool.singleton
      (.classicalQuery (model := geometry.model G) .groupOperation) 2 +
    ResourcePool.singleton (.classicalQuery (model := geometry.model G) .equalityTest)

private def recoveryChecksPool (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    ResourcePool (geometry.model G) :=
  floorOperationEnvelope (geometry.model G) (geometry.orderWidth + 1) geometry.phaseWidth +
    (groupCheckPool geometry G + (operationPool (geometry.model G) (.bit .and) +
      operationPool (geometry.model G) (.bit .and)))

private lemma seq_pool_le {model : ExecutionModel} {pre middle post : RuntimeCtx model.kind}
    (first : Circuit model pre middle) (next : Circuit model middle post)
    (path : (first.seq next).Path) {firstLimit nextLimit : ResourcePool model}
    (firstBound : first.resourcePool path.1 ≤ firstLimit)
    (nextBound : next.resourcePool path.2 ≤ nextLimit) :
    (first.seq next).resourcePool path ≤ firstLimit + nextLimit := by
  change first.resourcePool path.1 + next.resourcePool path.2 ≤ firstLimit + nextLimit
  exact add_le_add firstBound nextBound

private lemma recovery_checks_pool_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (refs : AttemptRefs ctx t)
    (path : (recoverSampleChecks inputs sample refs).Path) :
    (recoverSampleChecks inputs sample refs).resourcePool path ≤ recoveryChecksPool geometry G := by
  let floor := floorIntoCells (model := native) inputs.order sample refs.inverseSuccess
    refs.candidate refs.reconstruction
  let gates := AlgorithmGate.Ratio.model 1 (n + 1)
  let candidate := CInputRef.storage refs.candidate.toCStorageRef
  let group := groupCheck (gates := gates) (oracles := geometry.oracleModel) inputs.generator
    inputs.target candidate refs.powerEqualsTarget
  let raw := BitWord.instruction (execution := native) (rawAcceptanceOp refs)
  let selected := BitWord.instruction (execution := native) (candidateAcceptanceOp refs)
  have floorBound : floor.resourcePool path.1 ≤ floorOperationEnvelope native (n + 1) t :=
    floorIntoCells_pool_le (model := native) inputs.order sample refs.inverseSuccess refs.candidate
      refs.reconstruction path.1
  have groupBound : group.resourcePool path.2.1 ≤ groupCheckPool geometry G :=
    groupCheck_pool_le (gates := gates) (oracles := geometry.oracleModel)
      inputs.generator inputs.target candidate refs.powerEqualsTarget path.2.1
  have rawBound : raw.resourcePool path.2.2.1 ≤ operationPool native (.bit .and) :=
    (instruction_pool_eq (model := native) (rawAcceptanceOp refs) path.2.2.1).le
  have selectedBound : selected.resourcePool path.2.2.2 ≤ operationPool native (.bit .and) :=
    (instruction_pool_eq (model := native) (candidateAcceptanceOp refs) path.2.2.2).le
  have tail := seq_pool_le raw selected path.2.2 rawBound selectedBound
  have verification := seq_pool_le group (raw.seq selected) path.2 groupBound tail
  exact seq_pool_le floor (group.seq (raw.seq selected)) path floorBound verification

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
