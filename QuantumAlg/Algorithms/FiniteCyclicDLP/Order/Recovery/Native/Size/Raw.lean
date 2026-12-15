/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Placement
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Scale.Placement
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Size
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Components.Classical.Word.PowerOfTwo
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds

/-! # Stored syntax of raw recovery, including its known-order loaders -/

namespace QuantumAlg.FiniteCyclicDLP.OrderRecovery.Native

open Execution ClassicalWorkspace ClassicalRoutines ClassicalAlgorithms.Modular
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open ClassicalRoutines.NumberTheory.Checked.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma loaded_inverse_size (spec : ModulusSpec width)
    (input : CInputRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (inverse : CWriteRef ctx (.unsignedWord width)) :
    (withCheckedInverse (model := model) spec input success inverse).size ≤ 4 * width + 118 := by
  unfold withCheckedInverse
  refine (withCells_size_le ctx (checkedInverseShapes width) _ (4 * width + 114) ?_).trans ?_
  · intro inner cells _distinct transport _separate
    rw [checkedInverseBody, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
      ConstantWord.constantWord_size, withWidenedXgcd_size, Shared.checkedSelection_size]
    omega
  · simp only [checkedInverseShapes, List.length_cons, List.length_nil, Nat.reduceAdd]
    omega

private lemma preparation_size (spec : ModulusSpec width)
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width) :
    (preparationBody (model := model) spec input refs).size ≤ 16 * width + 48 := by
  let decode := TerminalDecode.into (model := model) .bigEndian
    (packedInput ctx (width + width)) (writeUnderDecode refs.decoded (width + width))
  have decoded : decode.size = 6 * (width + width) + 1 := TerminalDecode.into_size .bigEndian _ _
  have split : (Word.Split.splitInto (model := model) refs.split).size = 6 := rfl
  have seeded : (scaleSeed (model := model) refs.denominator).size = 4 := rfl
  have finalize : (preparationScaleFinalize (model := model) refs).size = 19 := rfl
  rw [preparationBody, preparationDecodeSeed, preparationDecode, preparationConstants,
    Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_seq_size, ConstantWord.constantWord_size, split, seeded, finalize]
  change 1 + (1 + (1 + (1 + (1 + 1 + decode.size)) + 6) + (1 + (4 * (width + 1) + 1) + 4)) +
    19 ≤ _
  omega

private lemma exposure_size (spec : ModulusSpec width) (refs : PreparationRefs ctx width)
    (success : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (withCheckedExposure (model := model) spec refs success candidate reconstruction).size ≤
      4 * width + 152 := by
  unfold withCheckedExposure
  refine (withCells_size_le ctx (checkedResultShapes width) _ (4 * width + 150) ?_).trans ?_
  · intro inner cells _distinct transport _separate
    rw [checkedExposureBody, Circuit.circuit_seq_size, Binary.Runtime.norm_exposure_size]
    have checking := loaded_inverse_size (model := model) spec
      (transport.liftInput (scaleRead refs.left)) (checkedSuccessCell cells)
      (checkedInverseCell cells)
    omega
  · simp only [checkedResultShapes, List.length_cons, List.length_nil, Nat.reduceAdd]
    omega

/-- Independent width bound covering both original modulus loads and all selected arms. -/
lemma raw_recovery_size_le (spec : ModulusSpec width)
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (success : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (singleIntoCells (model := model) spec input success candidate reconstruction).size ≤
      20 * width + 224 := by
  unfold singleIntoCells withPreparation
  refine (withCells_size_le ctx (preparationShapes width) _ (20 * width + 201) ?_).trans ?_
  · intro inner cells _distinct transport _separate
    rw [Circuit.circuit_seq_size]
    have prep := preparation_size (model := model) spec (transport.liftInput input)
      (preparationRefs cells)
    have expose := exposure_size (model := model) spec (preparationRefs cells)
      (transport.liftWrite success) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction)
    refine (Nat.add_le_add (Nat.add_le_add_left prep 1) expose).trans ?_
    omega
  · simp only [preparationShapes, List.length_cons, List.length_nil, Nat.reduceAdd]
    omega

end

end QuantumAlg.FiniteCyclicDLP.OrderRecovery.Native
