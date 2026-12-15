/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Counts
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Bounds
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources

/-! # The original floor arithmetic pays for the actual stored-order resize and native steps -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open ClassicalRoutines.NumberTheory.Checked.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

private def resizeOrderCharge (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordResize sourceWidth (width + 1)))

private def floorPreparationEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : ResourcePool model :=
  ((measuredDecodeEnvelope (model := model) (width + width) +
    ResourcePool.ofList (Word.Split.splitTrace (model := model) width width)) +
    (ResourcePool.singleton (resizeOrderCharge model sourceWidth width) +
      ResourcePool.ofList (preparationSeedEvents model width))) +
    ((ResourcePool.ofList (scaleBodyEvents (model := model) width) +
      ResourcePool.ofList (scaleBodyEvents (model := model) width)) +
        preparationFinalEnvelope model width)

private lemma floorPreparation_pool_le
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (path : (floorPreparation (model := model) order sample refs).Path) :
    (floorPreparation (model := model) order sample refs).resourcePool path ≤
      floorPreparationEnvelope model sourceWidth width := by
  let decoder := measuredDecodeInto (model := model) sample refs.decoded
  let splitter := Word.Split.splitInto (model := model) refs.split
  let loaded := BitWord.instruction (execution := model)
    (ClassicalOp.wordResize sourceWidth (width + 1) ctx order refs.modulusWide)
  let seed := scaleSeed (model := model) refs.denominator
  let scale := preparationScale (model := model) refs
  let finalize := preparationFinalize (model := model) refs
  have load : loaded.eventTrace path.1.2.1 = [resizeOrderCharge model sourceWidth width] := by
    unfold loaded resizeOrderCharge
    rw [BitWord.bitWord_instruction_eventTrace]
    rfl
  have decode := measuredDecodeInto_resourcePool_le sample refs.decoded path.1.1.1
  have split := Word.Split.splitInto_events (model := model) refs.split path.1.1.2
  have seeded := preparationSeed_eventTrace (model := model) refs.denominator path.1.2.2
  have scaled := scalePairBody_eventTrace (model := model) (scaleRead refs.rawLeft)
    (scaleRead refs.rawRight) (scaleRead refs.modulusWide) (scaleRead refs.denominator)
    refs.product refs.division refs.left refs.right path.2.1
  have final := preparationFinalize_eventTrace (model := model) refs path.2.2
  change scale.eventTrace path.2.1 = _ at scaled
  change ResourcePool.ofList
    (((decoder.eventTrace path.1.1.1 ++ splitter.eventTrace path.1.1.2) ++
      (loaded.eventTrace path.1.2.1 ++ seed.eventTrace path.1.2.2)) ++
      (scale.eventTrace path.2.1 ++ finalize.eventTrace path.2.2)) ≤ _
  rw [split, load, seeded, scaled, final]
  simp only [floorPreparationEnvelope, preparationFinalEnvelope, ResourcePool.ofList_append,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  have selected : ResourcePool.ofList (negateEvents model width
      (negateBranchZero path.2.2.2.2)) ≤
      ResourcePool.max (ResourcePool.ofList (negateEvents model width true))
        (ResourcePool.ofList (negateEvents model width false)) := by
    cases negateBranchZero path.2.2.2.2
    · exact ResourcePool.le_max_right _ _
    · exact ResourcePool.le_max_left _ _
  exact add_le_add (add_le_add (add_le_add decode le_rfl) le_rfl)
    (add_le_add le_rfl (add_le_add le_rfl selected))

private def floorExposureEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  Shared.checkedInverseEnvelope model width +
    ResourcePool.ofList (selectedExposureEvents model width true)

private lemma floorCheckedExposure_pool_le (refs : PreparationRefs ctx width)
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorCheckedExposure (model := model) refs status candidate reconstruction).Path) :
    (floorCheckedExposure (model := model) refs status candidate reconstruction).resourcePool
      path ≤ floorExposureEnvelope model width := by
  unfold floorCheckedExposure withCells
  refine withCellsFrom_pool_le (model := model) (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ lift _ => floorCheckedExposureBody (model := model)
      (lift.liftInput (scaleRead refs.left)) (lift.liftInput (scaleRead refs.negatedRight))
      (lift.liftInput (scaleRead refs.modulusWide)) (checkedSuccessCell cells)
      (checkedInverseCell cells) (lift.liftWrite status) (lift.liftWrite candidate)
      (lift.liftWrite reconstruction))
    (floorExposureEnvelope model width) ?_ path
  intro inner cells distinct lift separated selected
  let left := lift.liftInput (scaleRead refs.left)
  let right := lift.liftInput (scaleRead refs.negatedRight)
  let modulus := lift.liftInput (scaleRead refs.modulusWide)
  let success := checkedSuccessCell cells
  let inverse := checkedInverseCell cells
  let checked := Shared.withCheckedInverse (model := model) left modulus success inverse
  let input := CInputRef.product left (.product right (scaleRead inverse))
  let expose := withSelectedExposure (model := model) input modulus (scaleRead success)
    (lift.liftWrite status) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change checked.resourcePool selected.1 + expose.resourcePool selected.2 ≤ _
  exact add_le_add (Shared.withCheckedInverse_pool_le modulus left success inverse selected.1)
    (selectedExposure_pool_le input modulus (scaleRead success) (lift.liftWrite status)
      (lift.liftWrite candidate) (lift.liftWrite reconstruction) selected.2)

private def floorOperationEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : ResourcePool model :=
  floorPreparationEnvelope model sourceWidth width + floorExposureEnvelope model width

/-- The same executed floor code is bounded by width-dependent native arithmetic coordinates. -/
lemma floorIntoCells_pool_le (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorIntoCells (model := model) order sample status candidate reconstruction).Path) :
    (floorIntoCells (model := model) order sample status candidate reconstruction).resourcePool
      path ≤ floorOperationEnvelope model sourceWidth width := by
  unfold floorIntoCells withCells
  refine withCellsFrom_pool_le (model := model) (Transport.id ctx) (preparationShapes width)
    (fun cells _ lift _ =>
      let refs := preparationRefs cells
      (floorPreparation (model := model) (lift.liftInput order) (lift.liftInput sample) refs).seq
        (floorCheckedExposure (model := model) refs (lift.liftWrite status)
          (lift.liftWrite candidate) (lift.liftWrite reconstruction)))
    (floorOperationEnvelope model sourceWidth width) ?_ path
  intro inner cells distinct lift separated selected
  let refs := preparationRefs cells
  let prepare := floorPreparation (model := model) (lift.liftInput order) (lift.liftInput sample)
    refs
  let checked := floorCheckedExposure (model := model) refs (lift.liftWrite status)
    (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change prepare.resourcePool selected.1 + checked.resourcePool selected.2 ≤ _
  exact add_le_add (floorPreparation_pool_le (lift.liftInput order) (lift.liftInput sample)
    refs selected.1) (floorCheckedExposure_pool_le refs (lift.liftWrite status)
    (lift.liftWrite candidate) (lift.liftWrite reconstruction) selected.2)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
