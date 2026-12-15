/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Execution
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Scale

/-! # Actual nearest preparation with a paid order read -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

noncomputable section

open Execution ClassicalWorkspace RawRecovery.Native

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width orderWidth : Nat}

/-- Resize the actual order operand and seed the unchanged nearest denominator. -/
def storedPreparationConstants (order : CInputRef ctx (.unsignedWord orderWidth))
    (refs : PreparationRefs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model)
    (Word.PowerOfTwo.Scale.resizeOp order refs.modulusWide))
    (scaleSeed (model := model) refs.denominator)

/-- Retain the order resize path and the actual initial power-of-two instruction. -/
def storedPreparationConstantsStep (order : CInputRef ctx (.unsignedWord orderWidth))
    (refs : PreparationRefs ctx width) (store : Store ctx) :
    Store ctx × (storedPreparationConstants (model := model) order refs).Path :=
  let resized := BitWord.instructionStep (execution := model)
    (Word.PowerOfTwo.Scale.resizeOp order refs.modulusWide) store
  let seeded := scaleSeedStep (model := model) refs.denominator resized.1
  (seeded.1, (resized.2, seeded.2))

/-- The original measured decode and nearest arithmetic consume the retained order word. -/
def storedPreparationBody (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1)))) : Circuit model ctx ctx :=
  .seq (.seq (preparationDecode (model := model) input refs)
    (storedPreparationConstants (model := model) order refs))
    (.seq (preparationScale (model := model) refs half)
      (preparationFinalize (model := model) refs))

/-- All four actual stages contribute their own chronological paths. -/
def storedPreparationStep (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1)))) (store : Store ctx) :
    Store ctx × (storedPreparationBody (model := model) order input refs half).Path :=
  let decoded := preparationDecodeStep (model := model) input refs store
  let seeded := storedPreparationConstantsStep (model := model) order refs decoded.1
  let scaled := preparationScaleStep (model := model) refs half seeded.1
  let final := preparationFinalizeStep (model := model) refs scaled.1
  (final.1, ((decoded.2, seeded.2), (scaled.2, final.2)))

/-- Allocate the same fourteen original cells around the stored-order preparation and consumer. -/
def withStoredPreparation (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (consumer : ∀ {inner : RuntimeCtx model.kind}, PreparationRefs inner width →
      Transport ctx inner → Circuit model inner inner) : Circuit model ctx ctx :=
  withCells (model := model) ctx (preparationShapes width) fun cells _ transport _ =>
    .seq (storedPreparationBody (model := model) (transport.liftInput order)
      (transport.liftInput input) (preparationRefs cells.tail) cells.head.ref)
      (consumer (preparationRefs cells.tail) transport)

variable {environment : model.Environment}

private lemma storedPreparationConstants_execute
    (order : CInputRef ctx (.unsignedWord orderWidth)) (refs : PreparationRefs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (storedPreparationConstants (model := model) order refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := storedPreparationConstantsStep (model := model) order refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let op := Word.PowerOfTwo.Scale.resizeOp order refs.modulusWide
  exact (RawRecovery.Native.execute_preservingServiceSequence
    (environment := environment) (BitWord.instruction (execution := model) op)
    (scaleSeed (model := model) refs.denominator)
    (BitWord.instructionStep (execution := model) op)
    (scaleSeedStep (model := model) refs.denominator)
    (fun reference _ _ initial =>
      (BitWord.bitWord_instruction_execute (execution := model) op environment initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    (scaleSeed_execute (model := model) refs.denominator) Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The new stored-order program retains exactly the original Reference and History matrices. -/
lemma storedPreparationBody_execute
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (storedPreparationBody (model := model) order input refs half).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let result := storedPreparationStep (model := model) order input refs half entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (RawRecovery.Native.execute_preservingServiceSequence
    ((preparationDecode (model := model) input refs).seq
      (storedPreparationConstants (model := model) order refs))
    ((preparationScale (model := model) refs half).seq
      (preparationFinalize (model := model) refs))
    (fun before =>
      let decoded := preparationDecodeStep (model := model) input refs before
      let seeded := storedPreparationConstantsStep (model := model) order refs decoded.1
      (seeded.1, (decoded.2, seeded.2)))
    (fun before =>
      let scaled := preparationScaleStep (model := model) refs half before
      let final := preparationFinalizeStep (model := model) refs scaled.1
      (final.1, (scaled.2, final.2))) ?_ ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (RawRecovery.Native.execute_preservingServiceSequence
      (preparationDecode (model := model) input refs)
      (storedPreparationConstants (model := model) order refs)
      (preparationDecodeStep (model := model) input refs)
      (storedPreparationConstantsStep (model := model) order refs)
      (preparationDecode_execute (model := model) input refs)
      (storedPreparationConstants_execute (model := model) order refs) reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (RawRecovery.Native.execute_preservingServiceSequence
      (preparationScale (model := model) refs half) (preparationFinalize (model := model) refs)
      (preparationScaleStep (model := model) refs half)
      (preparationFinalizeStep (model := model) refs)
      (preparationScale_execute (model := model) refs half)
      (preparationFinalize_execute (model := model) refs) reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
