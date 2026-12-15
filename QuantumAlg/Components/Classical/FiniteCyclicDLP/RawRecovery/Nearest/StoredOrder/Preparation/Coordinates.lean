/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Preparation.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Preparation

/-! # Native event coordinates of the actual stored-order nearest preparation -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

open Execution RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

/-- Every actual preparation path has its original chronological component trace. -/
private lemma storedPreparationBody_eventTrace (source : CInputRef ctx (.unsignedWord sourceWidth))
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
  let decoded := preparationDecode (model := model) input refs
  let constants := storedPreparationConstants (model := model) source refs
  let scale := preparationScale (model := model) refs half
  let finalize := preparationFinalize (model := model) refs
  change (decoded.seq constants).Path × (scale.seq finalize).Path at path
  let resize := ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide
  let resizePath : (BitWord.instruction (execution := model) resize).Path := path.1.2.1
  have resizeLabel : resize.label = .wordResize sourceWidth (width + 1) := rfl
  have resized := BitWord.bitWord_instruction_eventTrace (execution := model) resize resizePath
  change (((measuredDecodeInto (model := model) input refs.decoded).eventTrace path.1.1.1 ++
      (Word.Split.splitInto (model := model) refs.split).eventTrace path.1.1.2) ++
    ((BitWord.instruction (execution := model) resize).eventTrace resizePath ++
      (scaleSeed (model := model) refs.denominator).eventTrace path.1.2.2)) ++
    ((preparationScale (model := model) refs half).eventTrace path.2.1 ++
      (preparationFinalize (model := model) refs).eventTrace path.2.2) = _
  have scaled : (preparationScale (model := model) refs half).eventTrace path.2.1 =
      scaleBodyEvents (model := model) width ++ scaleBodyEvents (model := model) width :=
    congrArg₂ List.append
        (scaleBody_eventTrace (scaleRefs refs half false) path.2.1.1)
        (scaleBody_eventTrace (scaleRefs refs half true) path.2.1.2)
  rw [Word.Split.splitInto_events, preparationSeed_eventTrace, preparationFinalize_eventTrace,
    scaled, resized, resizeLabel]

variable (event : Resource.Event model)
  (outside : ∀ coordinate, event ≠ .classicalOperation coordinate)

include outside in
private lemma measuredDecoder_envelope_count_zero (count : Nat) :
    ResourcePool.count event (measuredDecodeEnvelope (model := model) count) = 0 := by
  simp only [measuredDecodeEnvelope, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    ResourcePool.count_add, ResourcePool.count_scale]
  simp [measuredPackEvent, TerminalDecode.shiftEvent, TerminalDecode.incrementEvent,
    ResourcePool.singleton, ResourcePool.count, outside]

include outside in
/-- The original measured input is read by paid classical instructions throughout preparation. -/
lemma storedPreparationBody_nonclassical_count_zero
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width) (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (path : (storedPreparationBody (model := model) order sample refs half).Path) :
    ResourcePool.count event
      ((storedPreparationBody (model := model) order sample refs half).resourcePool path) = 0 := by
  have decode : ResourcePool.count event (ResourcePool.ofList
      ((measuredDecodeInto (model := model) sample refs.decoded).eventTrace path.1.1.1)) = 0 :=
    Nat.eq_zero_of_le_zero (((ResourcePool.le_iff_count.mp
      (measuredDecodeInto_resourcePool_le sample refs.decoded path.1.1.1)) event).trans_eq
        (measuredDecoder_envelope_count_zero event outside (width + width)))
  rw [Circuit.resourcePool, storedPreparationBody_eventTrace]
  simp only [ResourcePool.ofList_append, ResourcePool.count_add, decode]
  suffices counted : List.count event (negateEvents model width
      (negateBranchZero path.2.2.2.2)) = 0 by
    simpa [Word.Split.splitTrace, Word.Split.shiftTrace, preparationSeedEvents,
      Word.PowerOfTwo.shiftTrace, scaleBodyEvents, negateEvents,
      ResourcePool.ofList, ResourcePool.count, outside] using counted
  apply List.count_eq_zero_of_not_mem
  intro present
  simp only [negateEvents, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with equal | chosen
  · exact outside _ equal
  · split at chosen <;> exact outside _ chosen

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
