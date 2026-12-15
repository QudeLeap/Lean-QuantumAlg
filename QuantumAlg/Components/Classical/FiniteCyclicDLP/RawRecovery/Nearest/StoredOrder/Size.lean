/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Size

/-! # Stored-order nearest recovery size, including both sign and reconstruction arms -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

open Execution ClassicalWorkspace RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {sourceWidth width : Nat}

private lemma measured_decode_size
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (decoded : CWriteRef ctx (.unsignedWord (width + width))) :
    (measuredDecodeInto (model := model) sample decoded).size = 12 * width + 4 := by
  change 1 + (1 + 1 + (TerminalDecode.into (model := model) .bigEndian
    (packedInput ctx (width + width)) (writeUnderDecode decoded (width + width))).size) = _
  rw [TerminalDecode.into_size]
  omega

private lemma prepare_nearest_size (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1)))) :
    (storedPreparationBody (model := model) order sample refs half).size = 12 * width + 54 := by
  change 1 + (1 + (1 + (measuredDecodeInto (model := model) sample refs.decoded).size + 6) + 6) +
    (1 + 27 + 7) = _
  rw [measured_decode_size]
  omega

private lemma normalized_recovery_static_size
    (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (FiniteCyclicDLP.OutputShape width)) :
    (NormalizedRecovery.Native.withRecovery (model := model) input modulus output).size = 22 := by
  simp only [NormalizedRecovery.Native.withRecovery, NormalizedRecovery.Native.recoveryPlaced,
    NormalizedRecovery.Native.recoveryBody, Circuit.circuit_workspace_size,
    Circuit.circuit_seq_size, Modular.NativePower.Runtime.scopedMultiply_size,
    BitWord.instruction, Circuit.circuit_classical_size]

private lemma selected_exposure_size (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (status : CInputRef ctx .bit)
    (success : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (withSelectedExposure (model :=
      model) input modulus status success candidate reconstruction).size =
      31 := by
  simp only [withSelectedExposure, exposureBody, exposureCopyBody, Circuit.circuit_workspace_size,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size, Circuit.circuit_id_size,
    normalized_recovery_static_size, BitWord.instruction, Circuit.circuit_classical_size]

private lemma checked_nearest_size (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (withStoredCheckedExposure (model :=
      model) refs inverseSuccess candidate reconstruction).size =
      148 := by
  unfold withStoredCheckedExposure
  refine (withCells_size ctx (checkedResultShapes width) _ 146 ?_).trans ?_
  · intro inner cells distinct transport separated
    unfold storedCheckedExposureBody
    rw [Circuit.circuit_seq_size, NumberTheory.Checked.Native.Shared.withCheckedInverse_size,
      selected_exposure_size]
  · rfl

private lemma stored_nearest_static_size
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (storedSingleIntoCells (model := model) order sample inverseSuccess candidate
      reconstruction).size = 12 * width + 217 := by
  unfold storedSingleIntoCells withStoredPreparation
  refine (withCells_size ctx (Nearest.preparationShapes width) _ (12 * width + 203) ?_).trans ?_
  · intro inner cells distinct transport separated
    rw [Circuit.circuit_seq_size, prepare_nearest_size, checked_nearest_size]
    omega
  · change 14 + (12 * width + 203) = _
    omega

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
