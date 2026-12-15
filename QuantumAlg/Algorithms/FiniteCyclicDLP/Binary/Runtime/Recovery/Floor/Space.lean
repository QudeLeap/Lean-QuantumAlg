/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Bounds
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-! # Width-based resident classical space of the actual paid recovery floor -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines ClassicalAlgorithms.Modular
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open NumberTheory.Checked.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

private lemma floorPreparation_resident_le (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width) (path : (floorPreparation (model := model)
      order sample refs).Path) :
    (floorPreparation (model := model) order sample refs).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (width + width)) + ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visit present
  let decode := measuredDecodeInto (model := model) sample refs.decoded
  let split := Word.Split.splitInto (model := model) refs.split
  let seed := scaleSeed (model := model) refs.denominator
  let scale := preparationScale (model := model) refs
  let finish := preparationFinalize (model := model) refs
  change visit ∈ (((decode.visitedContexts path.1.1.1 ++ split.visitedContexts path.1.1.2) ++
    ([ctx] ++ seed.visitedContexts path.1.2.2)) ++ (scale.visitedContexts path.2.1 ++
      finish.visitedContexts path.2.2)) at present
  simp only [List.mem_append] at present
  rcases present with ((decoded | splitVisit) | (loadVisit | seedVisit)) |
    (scaleVisit | finishVisit)
  · exact (decode.residentSpace_le_peak_of_visited path.1.1.1 visit decoded).trans
      (measuredDecodeInto_resident sample refs.decoded path.1.1.1).le
  · exact (Word.Split.splitInto_visited refs.split path.1.1.2 visit splitVisit) ▸ le_add_self
  · exact (List.mem_singleton.mp loadVisit) ▸ le_add_self
  · exact (seed_visited refs.denominator path.1.2.2 visit seedVisit) ▸ le_add_self
  · exact (scale_visited refs path.2.1 visit scaleVisit) ▸ le_add_self
  · exact (final_visited refs path.2.2 visit finishVisit) ▸ le_add_self

private def floorExposureSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((checkedResultShapes width).map SpacePool.ofShape).sum +
    SpacePool.max (((checkedInverseShapes width).map SpacePool.ofShape).sum +
      checkedInverseActiveSpace kind width) (selectedRecoveryScratchSpace width true)

private lemma floorCheckedExposure_resident_le (refs : PreparationRefs ctx width)
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorCheckedExposure (model := model) refs status candidate reconstruction).Path) :
    (floorCheckedExposure (model := model) refs status candidate reconstruction).peakResidentSpace
      path ≤ floorExposureSpace model.kind width + ctx.residentSpace := by
  unfold floorCheckedExposure withCells
  refine withCellsFrom_resident_le (model := model) (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ lift _ => floorCheckedExposureBody (model := model)
      (lift.liftInput (scaleRead refs.left)) (lift.liftInput (scaleRead refs.negatedRight))
      (lift.liftInput (scaleRead refs.modulusWide)) (checkedSuccessCell cells)
      (checkedInverseCell cells) (lift.liftWrite status) (lift.liftWrite candidate)
      (lift.liftWrite reconstruction))
    (SpacePool.max (((checkedInverseShapes width).map SpacePool.ofShape).sum +
      checkedInverseActiveSpace model.kind width) (selectedRecoveryScratchSpace width true)) ?_ path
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
  refine (Circuit.peakResidentSpace_seq checked expose selected).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Shared.withCheckedInverse_resident_le modulus left success inverse selected.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (withSelectedExposure_resident_le input modulus (scaleRead success)
      (lift.liftWrite status) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
      selected.2).trans (add_le_add (SpacePool.le_max_right _ _) le_rfl)

private def floorScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((preparationShapes width).map SpacePool.ofShape).sum +
    SpacePool.max (SpacePool.ofShape (.bits (width + width))) (floorExposureSpace kind width)

/-- The expanded paid modulus and the two floors use the actual lexical preparation and inverse. -/
lemma floorIntoCells_resident_le (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) (path : (floorIntoCells (model := model)
      order sample status candidate reconstruction).Path) :
    (floorIntoCells (model := model) order sample status candidate reconstruction).peakResidentSpace
      path ≤ floorScratchSpace model.kind width + ctx.residentSpace := by
  unfold floorIntoCells withCells
  refine withCellsFrom_resident_le (model := model) (Transport.id ctx) (preparationShapes width)
    (fun cells _ lift _ =>
      let refs := preparationRefs cells
      (floorPreparation (model := model) (lift.liftInput order) (lift.liftInput sample) refs).seq
        (floorCheckedExposure (model := model) refs (lift.liftWrite status)
          (lift.liftWrite candidate) (lift.liftWrite reconstruction)))
    (SpacePool.max (SpacePool.ofShape (.bits (width + width)))
      (floorExposureSpace model.kind width))
    ?_ path
  intro inner cells distinct lift separated selected
  let refs := preparationRefs cells
  let prepare := floorPreparation (model := model) (lift.liftInput order) (lift.liftInput sample)
    refs
  let finish := floorCheckedExposure (model := model) refs (lift.liftWrite status)
    (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  refine (Circuit.peakResidentSpace_seq prepare finish selected).le.trans (SpacePool.max_le ?_ ?_)
  · exact (floorPreparation_resident_le (lift.liftInput order) (lift.liftInput sample)
      refs selected.1).trans (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (floorCheckedExposure_resident_le refs (lift.liftWrite status)
      (lift.liftWrite candidate) (lift.liftWrite reconstruction) selected.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
