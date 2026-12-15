/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Feedback
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Completion.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources

/-! # The complete actual paid Shor round fits independent native events -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines ClassicalWorkspace

noncomputable section

private abbrev Pool (width : Nat) := ResourcePool (CapacityQuery.model width)

private def readoutBudget (width : Nat) : Pool width :=
  (2 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
    (.measurement (2 : ℕ+)) +
    ResourcePool.singleton (model := CapacityQuery.model width) (.classicalOperation
      (Resource.ClassicalOpLabel.nominalEncoding (.packFiniteBits (2 * width))))

private def observationBudget (width : Nat) : Pool width :=
  Sampler.Capacity.drawBudget (model := CapacityQuery.model width) width +
    (DeclaredSource.eventEnvelope width (2 * width) BitWord.model .empty + readoutBudget width)

private def resetBudget (width : Nat) : Pool width :=
  (3 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
    (.measurement (2 : ℕ+)) +
    (3 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
      (.gate AlgorithmGate.Coordinate.singleQubit)

private def feedbackBudget (width : Nat) : Pool width :=
  ResourcePool.singleton (model := CapacityQuery.model width) (.classicalOperation
    (Resource.ClassicalOpLabel.nominalEncoding (.unpackOption width))) +
    ResourcePool.ofList (FirstAccepted.Direct.copyTrace (model := CapacityQuery.model width) width)

/-- Every genuine stage is charged at the public capacity width. -/
def eventBudget (width : Nat) : Pool width :=
  ((observationBudget width + CapacityRecovery.eventBudget (model := CapacityQuery.model width)
    width) + resetBudget width) + feedbackBudget width

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma allocation_trace (path : (CapacityObservation.allocate ctx width).Path) :
    (CapacityObservation.allocate ctx width).eventTrace path = [] := by
  let cells := MeasurementCells.allocate (model := CapacityQuery.model width)
    (CapacityObservation.packedContext ctx width) 2 (2 * width)
  change cells.eventTrace path.2 = []
  exact MeasurementCells.allocate_eventTrace (model := CapacityQuery.model width)
    (CapacityObservation.packedContext ctx width) 2 (2 * width) path.2

private lemma observed_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (CapacityObservation.code ctx width wires modulus sample parameter).Path) :
    (CapacityObservation.code ctx width wires modulus sample parameter).resourcePool path ≤
      observationBudget width := by
  let sampleCode := Sampler.Capacity.draw (model := CapacityQuery.model width)
    modulus sample parameter
  let measure := CapacityObservation.memberReadout ctx width wires
    (.storage parameter.toCStorageRef)
  change ResourcePool.ofList (sampleCode.eventTrace path.1 ++
    ((CapacityObservation.allocate ctx width).eventTrace path.2.1 ++
      measure.eventTrace path.2.2)) ≤ _
  rw [allocation_trace, List.nil_append, ResourcePool.ofList_append]
  change sampleCode.resourcePool path.1 + measure.resourcePool path.2.2 ≤ _
  exact add_le_add (Sampler.Capacity.draw_pool_le (model := CapacityQuery.model width)
    modulus sample parameter path.1)
    (CapacityObservation.memberReadout_pool_eq ctx width wires _ path.2.2).le

private lemma recovery_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (path : (recover modulus parameter phase output).Path) :
    (recover modulus parameter phase output).resourcePool path ≤
      CapacityRecovery.eventBudget (model := CapacityQuery.model width) width := by
  apply ClassicalWorkspace.withCellsFrom_pool_le (model := CapacityQuery.model width)
    (Transport.id ctx) (fields width) (recoverBody modulus parameter phase output)
  intro inner cells _ transport _ selected
  exact CapacityRecovery.code_pool_le (model := CapacityQuery.model width)
    (refs cells transport modulus parameter phase output) selected

private lemma feedback_pool_le (refs : FeedbackRefs ctx width) (path : (feedback refs).Path) :
    (feedback refs).resourcePool path ≤ feedbackBudget width := by
  let lifted := liftFeedback refs
  let input : CInputRef (CapacityObservation.post ctx width) (.option (.unsignedWord width)) :=
    .storage lifted.result.toCStorageRef
  let selector := lifted.selector
  let unpack := BitWord.instruction (execution := CapacityQuery.model width)
    (FirstAccepted.Direct.Optional.unpackOp input selector)
  let select := FirstAccepted.Direct.into (model := CapacityQuery.model width)
    (FirstAccepted.Direct.Optional.eligible selector)
    (FirstAccepted.Direct.Optional.candidate selector) selector.selection
  change ResourcePool.ofList (unpack.eventTrace path.1 ++ select.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  have unpackTrace := BitWord.bitWord_instruction_eventTrace (execution := CapacityQuery.model
    width) (FirstAccepted.Direct.Optional.unpackOp input selector) path.1
  change ResourcePool.ofList ((BitWord.instruction (execution := CapacityQuery.model width)
    (FirstAccepted.Direct.Optional.unpackOp input selector)).eventTrace path.1) +
      select.resourcePool path.2 ≤ _
  rw [unpackTrace]
  exact add_le_add le_rfl (FirstAccepted.Direct.into_pool_le (model := CapacityQuery.model width)
    (FirstAccepted.Direct.Optional.eligible selector)
    (FirstAccepted.Direct.Optional.candidate selector) selector.selection path.2)

/-- Every actual round path charges its own sampled input, recovery, reset and feedback. -/
lemma attempt_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (attempt modulus sample parameter refs wires).Path) :
    (attempt modulus sample parameter refs wires).resourcePool path ≤ eventBudget width := by
  let observed := CapacityObservation.code ctx width wires modulus sample parameter
  let recoverModulus := CapacityObservation.liftInput ctx width modulus
  let recoverParameter := CapacityObservation.liftInput ctx width
    (.storage parameter.toCStorageRef)
  let phase := CInputRef.storage (CapacityObservation.phaseRef ctx width).toCStorageRef
  let recoverOutput := CapacityObservation.liftWrite ctx width refs.result
  let recovered := recover recoverModulus recoverParameter phase recoverOutput
  change ResourcePool.ofList
    (((observed.eventTrace path.1.1.1 ++ recovered.eventTrace path.1.1.2) ++
      (reset wires).eventTrace path.1.2) ++ (feedback refs).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append, ResourcePool.ofList_append]
  change ((observed.resourcePool path.1.1.1 + recovered.resourcePool path.1.1.2) +
    (reset wires).resourcePool path.1.2) + (feedback refs).resourcePool path.2 ≤ _
  exact add_le_add (add_le_add (add_le_add
    (observed_pool_le modulus sample parameter wires path.1.1.1)
    (recovery_pool_le recoverModulus recoverParameter phase recoverOutput path.1.1.2))
    (reset_pool_le wires path.1.2)) (feedback_pool_le refs path.2)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
