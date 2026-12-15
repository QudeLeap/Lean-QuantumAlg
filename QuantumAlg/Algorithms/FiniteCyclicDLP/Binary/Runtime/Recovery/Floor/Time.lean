/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Time

/-! # The borrowed-order floor recovery has zero quantum time on every actual path -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width sourceWidth : Nat}

private abbrev quantumDuration : Resource.Event model → Nat := Resource.Event.quantumDuration

private lemma word_time {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    (BitWord.instruction (execution := model) op).quantumTime path = 0 :=
  Circuit.quantumTime_classical _ _

private lemma word_repeat_time {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (count : Nat) (path : (BitWord.repeatInstruction (execution := model) op count).Path) :
    (BitWord.repeatInstruction (execution := model) op count).quantumTime path = 0 := by
  unfold BitWord.repeatInstruction
  rw [Circuit.quantumTime_iterate_of_constant count _ 0 (word_time op), Nat.mul_zero]

private lemma floorPreparation_time (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (path : (floorPreparation (model := model) order sample refs).Path) :
    (floorPreparation (model := model) order sample refs).quantumTime path = 0 := by
  have decoded := measuredDecodeInto_depth_le (model := model) sample refs.decoded
    quantumDuration path.1.1.1
  have decoder : (measuredDecodeInto (model := model) sample refs.decoded).quantumTime
      path.1.1.1 = 0 := by
    simp only [quantumDuration, measuredPackEvent, TerminalDecode.shiftEvent,
      TerminalDecode.incrementEvent, Resource.Event.quantumDuration_classicalOperation,
      Nat.add_zero, Nat.mul_zero] at decoded
    exact Nat.eq_zero_of_le_zero decoded
  have splitShift := word_repeat_time (model := model) (Word.Split.shiftOp refs.split.work)
    width path.1.1.2.2.1
  have seedShift := word_repeat_time (model := model) (Word.PowerOfTwo.shiftOp refs.denominator)
    width path.1.2.2.2
  have negation : (negateBody (model := model) (scaleRead refs.modulus) (scaleRead refs.right)
      (scaleRead refs.zero) refs.negationFlag refs.negatedRight).quantumTime path.2.2.2 = 0 := by
    rcases path.2.2.2 with ⟨head, selected | alternate⟩
    · rfl
    · rfl
  change (measuredDecodeInto (model := model) sample refs.decoded).quantumTime path.1.1.1 +
    (0 + ((Word.Split.shiftInto (model := model) width refs.split.work).quantumTime
      path.1.1.2.2.1 + 0)) +
    (0 + (0 + (Word.PowerOfTwo.shiftInto (model := model) width refs.denominator).quantumTime
      path.1.2.2.2)) +
    (0 + (0 + (negateBody (model := model) (scaleRead refs.modulus) (scaleRead refs.right)
      (scaleRead refs.zero) refs.negationFlag refs.negatedRight).quantumTime path.2.2.2)) = 0
  change (Word.Split.shiftInto (model := model) width refs.split.work).quantumTime
    path.1.1.2.2.1 = 0 at splitShift
  change (Word.PowerOfTwo.shiftInto (model := model) width refs.denominator).quantumTime
    path.1.2.2.2 = 0 at seedShift
  rw [decoder, splitShift, seedShift, negation]

private lemma exposure_time (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (success : CInputRef ctx .bit)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (withSelectedExposure (model := model) input modulus success inverseSuccess
      candidate reconstruction).Path) :
    (withSelectedExposure (model := model) input modulus success inverseSuccess
      candidate reconstruction).quantumTime path = 0 := by
  have bound := selectedExposure_depth_le input modulus success inverseSuccess candidate
    reconstruction (Resource.Event.quantumDuration (model := model)) path
  apply Nat.eq_zero_of_le_zero
  refine bound.trans_eq ?_
  unfold selectedExposureDepthLimit
  simp [Modular.NativePower.multiplyDepth, exposureCopyEvents, Resource.Event.quantumDuration]

private lemma floorCheckedExposure_time (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).Path) :
    (floorCheckedExposure (model := model) refs inverseSuccess candidate reconstruction).quantumTime
      path = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold floorCheckedExposure withCells Circuit.quantumTime
  refine withCellsFrom_depth_le (Transport.id ctx) _ _ quantumDuration 0 ?_ path
  intro inner cells distinct lift separated selected
  let left := lift.liftInput (scaleRead refs.left)
  let right := lift.liftInput (scaleRead refs.negatedRight)
  let modulus := lift.liftInput (scaleRead refs.modulusWide)
  let success := checkedSuccessCell cells
  let inverse := checkedInverseCell cells
  let check := NumberTheory.Checked.Native.Shared.withCheckedInverse (model := model)
    left modulus success inverse
  let expose := withSelectedExposure (model := model)
    (.product left (.product right (scaleRead inverse))) modulus (scaleRead success)
    (lift.liftWrite inverseSuccess) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change check.quantumTime selected.1 + expose.quantumTime selected.2 ≤ 0
  exact Nat.add_le_add (NumberTheory.Checked.Native.Shared.withCheckedInverse_depth_zero
    modulus left success inverse quantumDuration (fun _ => rfl) selected.1).le
    (exposure_time _ _ _ _ _ _ selected.2).le

/-- Every actual floor-and-inverse path stays within the classical pipeline. -/
lemma floorIntoCells_quantumTime (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorIntoCells (model := model) order sample inverseSuccess candidate
      reconstruction).Path) :
    (floorIntoCells (model := model) order sample inverseSuccess candidate
      reconstruction).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold floorIntoCells withCells Circuit.quantumTime
  refine withCellsFrom_depth_le (Transport.id ctx) _ _ quantumDuration 0 ?_ path
  intro inner cells distinct lift separated selected
  let refs := preparationRefs cells
  let first := floorPreparation (model := model) (lift.liftInput order)
    (lift.liftInput sample) refs
  let second := floorCheckedExposure (model := model) refs (lift.liftWrite inverseSuccess)
    (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change first.quantumTime selected.1 + second.quantumTime selected.2 ≤ 0
  exact Nat.add_le_add (floorPreparation_time _ _ _ selected.1).le
    (floorCheckedExposure_time _ _ _ _ selected.2).le

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
