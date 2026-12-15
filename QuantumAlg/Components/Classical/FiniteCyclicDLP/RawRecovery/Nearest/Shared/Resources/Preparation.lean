/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Preparation.Bounds

/-!
# Resources of the measured decode and stored-order preparation

One paid word resize loads the order into the existing destination. The real denominator
seed, two seven-operation nearest scalings and selected sign operation retain
their chronological paths. All fourteen supplied preparation cells stay live.
-/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared

open Execution ClassicalAlgorithms.Modular RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

/-- Every actual preparation path has its original chronological component trace. -/
lemma preparationBody_eventTrace (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).eventTrace path =
      (((measuredDecodeInto (model := model) input refs.decoded).eventTrace path.1.1.1 ++
          Word.Split.splitTrace (model := model) width width) ++
        ([.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordResize sourceWidth (width + 1)))] ++
          preparationSeedEvents model width)) ++
        ((scaleBodyEvents (model := model) width ++ scaleBodyEvents (model := model) width) ++
          ([.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize (width + 1) width))] ++
            negateEvents model width (negateBranchZero path.2.2.2.2))) := by
  change (((measuredDecodeInto (model := model) input refs.decoded).eventTrace path.1.1.1 ++
      (Word.Split.splitInto (model := model) refs.split).eventTrace path.1.1.2) ++
    ((BitWord.instruction (execution := model)
          (Word.PowerOfTwo.Scale.resizeOp source refs.modulusWide)).eventTrace
        path.1.2.1 ++
      (scaleSeed (model := model) refs.denominator).eventTrace path.1.2.2)) ++
    ((preparationScale (model := model) refs half).eventTrace path.2.1 ++
      (preparationFinalize (model := model) refs).eventTrace path.2.2) = _
  have scaled : (preparationScale (model := model) refs half).eventTrace path.2.1 =
      scaleBodyEvents (model := model) width ++ scaleBodyEvents (model := model) width :=
    congrArg₂ List.append
        (scaleBody_eventTrace (scaleRefs refs half false) path.2.1.1)
        (scaleBody_eventTrace (scaleRefs refs half true) path.2.1.2)
  rw [Word.Split.splitInto_events, preparationSeed_eventTrace, preparationFinalize_eventTrace,
    scaled, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- The original preparation bound includes the one actual finite-measurement packing operation. -/
lemma preparationBody_unitDepth_le (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).depth (fun _ => 1) path ≤
      6 * width + 22 := by
  have decoder := measuredDecodeInto_depth_le input refs.decoded (fun _ => 1) path.1.1.1
  change (((measuredDecodeInto (model := model) input refs.decoded).depth (fun _ => 1) path.1.1.1 +
      (Word.Split.splitInto (model := model) refs.split).depth (fun _ => 1) path.1.1.2) +
    ((BitWord.instruction (execution := model)
          (Word.PowerOfTwo.Scale.resizeOp source refs.modulusWide)).depth
      (fun _ => 1)
      path.1.2.1 +
      (scaleSeed (model := model) refs.denominator).depth (fun _ => 1) path.1.2.2)) +
    ((preparationScale (model := model) refs half).depth (fun _ => 1) path.2.1 +
      (preparationFinalize (model := model) refs).depth (fun _ => 1) path.2.2) ≤ _
  rw [Word.Split.splitInto_depth, preparationSeed_unitDepth, Nearest.preparationScale_unitDepth,
    preparationFinalize_unitDepth, BitWord.bitWord_instruction_depth]
  omega

/-- The unchanged original phases give an independent native preparation allowance. -/
def preparationEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : ResourcePool model :=
  ((measuredDecodeEnvelope (model := model) (width + width) +
    ResourcePool.ofList (Word.Split.splitTrace (model := model) width width)) +
    (ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize sourceWidth (width + 1)))] +
        ResourcePool.ofList (preparationSeedEvents model width))) +
    ((ResourcePool.ofList (scaleBodyEvents (model := model) width) +
      ResourcePool.ofList (scaleBodyEvents (model := model) width)) + preparationFinalEnvelope
        model width)

/-- Each actual original preparation path fits the independent phase allowances. -/
lemma preparationBody_pool_le (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).resourcePool path ≤
      preparationEnvelope model sourceWidth width := by
  have selected : ResourcePool.ofList (negateEvents model width (negateBranchZero path.2.2.2.2)) ≤
      ResourcePool.max (ResourcePool.ofList (negateEvents model width true))
        (ResourcePool.ofList (negateEvents model width false)) := by
    cases negateBranchZero path.2.2.2.2
    · exact ResourcePool.le_max_right _ _
    · exact ResourcePool.le_max_left _ _
  change ResourcePool.ofList ((storedPreparationBody (model := model) source input
    refs half).eventTrace path) ≤ _
  rw [preparationBody_eventTrace]
  simp only [ResourcePool.ofList_append]
  exact add_le_add
    (add_le_add (add_le_add (measuredDecodeInto_resourcePool_le input refs.decoded path.1.1.1)
      le_rfl) (add_le_add le_rfl le_rfl))
    (add_le_add le_rfl (add_le_add le_rfl selected))

/-- Independent duration bound retains all original serial dependencies and branch maxima. -/
def preparationDepthLimit (sourceWidth width : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  ((duration (measuredPackEvent (model := model) (width + width)) + (width + width) *
      (duration (TerminalDecode.shiftEvent (model := model) (width + width)) +
        duration (TerminalDecode.incrementEvent (model := model) (width + width))) +
      (((Word.Split.splitTrace (model := model) width width).map duration).sum)) +
    (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize sourceWidth (width + 1)))) +
        ((preparationSeedEvents model width).map duration).sum)) +
    ((((scaleBodyEvents (model := model) width).map duration).sum +
      ((scaleBodyEvents (model := model) width).map duration).sum) +
      (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize (width + 1) width))) +
        (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .equal width))) +
          max (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy width))))
            (duration (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .sub width)))))))

/-- Arbitrary native durations charge the full actual serial preparation. -/
lemma preparationBody_depth_le (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (duration : Resource.Event model → Nat)
    (path : (storedPreparationBody (model := model) source input refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).depth duration path ≤
      preparationDepthLimit sourceWidth width duration := by
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (measuredDecodeInto_depth_le input refs.decoded duration path.1.1.1)
        (split_duration refs.split duration path.1.1.2).le)
      (Nat.add_le_add (BitWord.bitWord_instruction_depth (execution := model)
        (Word.PowerOfTwo.Scale.resizeOp source refs.modulusWide)
        duration path.1.2.1).le
        (seed_duration refs.denominator duration path.1.2.2).le))
    (Nat.add_le_add (Nearest.scale_duration refs half duration path.2.1).le
      (final_duration_le refs duration path.2.2))

private lemma preparation_visited (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (storedPreparationBody (model := model) source input refs half).visitedContexts path) :
    visited ∈ (measuredDecodeInto (model := model) input refs.decoded).visitedContexts path.1.1.1 ∨
      visited = ctx := by
  change visited ∈
    (((measuredDecodeInto (model := model) input refs.decoded).visitedContexts path.1.1.1 ++
      (Word.Split.splitInto (model := model) refs.split).visitedContexts path.1.1.2) ++
      ((BitWord.instruction (execution := model)
          (Word.PowerOfTwo.Scale.resizeOp source refs.modulusWide)).visitedContexts path.1.2.1 ++
        (scaleSeed (model := model) refs.denominator).visitedContexts path.1.2.2)) ++
      ((preparationScale (model := model) refs half).visitedContexts path.2.1 ++
        (preparationFinalize (model := model) refs).visitedContexts path.2.2) at present
  simp only [List.mem_append] at present
  rcases present with ((decode | split) | (loaded | seed)) | (scaled | final)
  · exact Or.inl decode
  · exact Or.inr (Word.Split.splitInto_visited refs.split path.1.1.2 visited split)
  · change visited ∈ [ctx] at loaded
    exact Or.inr (List.mem_singleton.mp loaded)
  · exact Or.inr (seed_visited refs.denominator path.1.2.2 visited seed)
  · exact Or.inr (Nearest.scale_visited refs half path.2.1 visited scaled)
  · exact Or.inr (final_visited refs path.2.2 visited final)

/-- Only the actual finite-measurement decoder adds a cell inside the preparation body. -/
lemma preparationBody_resident_le (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (width + width)) + ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  rcases preparation_visited source input refs half path visited present with decoded | original
  · exact ((measuredDecodeInto (model := model) input refs.decoded).residentSpace_le_peak_of_visited
      path.1.1.1 visited decoded).trans
        (measuredDecodeInto_resident input refs.decoded path.1.1.1).le
  · exact original ▸ le_add_self

/-- The same actual decoder cell bounds auxiliary space beside all supplied preparation cells. -/
lemma preparationBody_auxiliary_le (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) source input
      refs half).Path) :
    (storedPreparationBody (model := model) source input refs half).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (width + width)) + ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  rcases preparation_visited source input refs half path visited present with decoded | original
  · exact ((measuredDecodeInto (model := model) input
    refs.decoded).auxiliarySpace_le_peak_of_visited
      path.1.1.1 visited decoded).trans
        (measuredDecodeInto_auxiliary input refs.decoded path.1.1.1).le
  · exact original ▸ le_add_self

/-- The actual preparation allocator charges the extra full-product-width half word. -/
lemma preparationSpace_eq (kind : ProblemKind) (width : Nat) :
    ((Nearest.preparationShapes width).map (SpacePool.ofShape (kind := kind))).sum =
      SpacePool.ofShape (.unsignedWord (width + (width + 1))) +
        ((RawRecovery.Native.preparationShapes width).map SpacePool.ofShape).sum := rfl

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared
