/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Attempt
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds

/-! # Independent static bounds for all stored recovery and group-dispatch arms -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines ClassicalAlgorithms.Modular
open ClassicalFiniteGroupOracle FiniteCyclicDLP.RawRecovery.Native OrderRecovery.Native

noncomputable section

private lemma floorPreparation_size_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width) :
    (floorPreparation (model := model) order sample refs).size ≤ 12 * width + 64 := by
  let decode := TerminalDecode.into (model := model) .bigEndian
    (packedInput ctx (width + width)) (writeUnderDecode refs.decoded (width + width))
  have decoded : decode.size = 6 * (width + width) + 1 :=
    TerminalDecode.into_size .bigEndian _ _
  have split : (Word.Split.splitInto (model := model) refs.split).size = 6 := rfl
  have seed : (floorOrderSeed (model := model) order refs).size = 6 := rfl
  have finalize : (preparationScaleFinalize (model := model) refs).size = 19 := rfl
  let splitCode := Word.Split.splitInto (model := model) refs.split
  let seedCode := floorOrderSeed (model := model) order refs
  let finish := preparationScaleFinalize (model := model) refs
  change 1 + (1 + (1 + (1 + (1 + 1 + decode.size)) + splitCode.size) + seedCode.size) +
    finish.size ≤ _
  change splitCode.size = 6 at split
  change seedCode.size = 6 at seed
  change finish.size = 19 at finalize
  omega

private lemma norm_exposure_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (order : CInputRef ctx (.unsignedWord (width + 1))) (success : CInputRef ctx .bit)
    (status : CWriteRef ctx .bit) (output : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (withSelectedExposure (model := model) input order success status output reconstruction).size =
      31 := by
  simp only [withSelectedExposure, exposureBody, exposureCopyBody,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.withRecovery,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryPlaced,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryBody,
    ClassicalRoutines.Modular.NativePower.Runtime.scopedMultiply_size,
    Circuit.circuit_workspace_size, Circuit.circuit_ifBit_size, Circuit.circuit_seq_size,
    Circuit.circuit_id_size, BitWord.instruction, Circuit.circuit_classical_size]

private lemma firstAccepted_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (inputs : FirstAccepted.Inputs ctx width) (selection : FirstAccepted.Refs ctx width) :
    (FirstAccepted.circuit (model := model) inputs selection).size = 9 := by
  rw [FirstAccepted.circuit, Circuit.circuit_seq_size, FirstAccepted.conditionalCopy,
    Circuit.circuit_ifBit_size]
  rfl

private lemma floorExposure_size_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (floorCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).size ≤ 180 := by
  unfold floorCheckedExposure
  refine (withCells_size_le (model := model) ctx (checkedResultShapes width) _ 178 ?_).trans ?_
  · intro inner cells distinct transport separated
    let left := transport.liftInput (scaleRead refs.left)
    let right := transport.liftInput (scaleRead refs.negatedRight)
    let modulus := transport.liftInput (scaleRead refs.modulusWide)
    let success := checkedSuccessCell cells
    let inverse := checkedInverseCell cells
    let checked := NumberTheory.Checked.Native.Shared.withCheckedInverse (model := model)
      left modulus success inverse
    let expose := withSelectedExposure (model := model)
      (.product left (.product right (scaleRead inverse))) modulus (scaleRead success)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction)
    change 1 + checked.size + expose.size ≤ 178
    have first : checked.size = 114 :=
      NumberTheory.Checked.Native.Shared.withCheckedInverse_size left modulus success inverse
    have second : expose.size = 31 := norm_exposure_size _ _ _ _ _ _
    rw [first, second]
    decide
  · exact le_rfl

private lemma floorIntoCells_size_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    (floorIntoCells (model := model) order sample inverseSuccess candidate reconstruction).size ≤
      12 * width + 258 := by
  unfold floorIntoCells
  refine (withCells_size_le ctx (preparationShapes width) _ (12 * width + 245) ?_).trans ?_
  · intro inner cells distinct transport separated
    let refs := preparationRefs cells
    have prep := floorPreparation_size_le (model := model) (transport.liftInput order)
      (transport.liftInput sample) refs
    have exposure := floorExposure_size_le (model := model) refs
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction)
    change 1 + (floorPreparation (model := model) (transport.liftInput order)
      (transport.liftInput sample) refs).size + (floorCheckedExposure (model := model)
        refs (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
        (transport.liftWrite reconstruction)).size ≤ _
    omega
  · change 13 + (12 * width + 245) ≤ _
    omega

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

private def recoveryArmSize (width cardinality : Nat) : Nat :=
  6 + (294 + 12 * width + width * (5 + (cardinality - 1 + cardinality)) +
    (cardinality - 1 + cardinality))

private lemma recoverSample_size_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry))
    (selection : FirstAccepted.Refs ctx geometry.phaseWidth) :
    (recoverSample inputs sample selection).size ≤
      recoveryArmSize geometry.phaseWidth (cardinality G) := by
  unfold recoverSample
  refine (withCells_size_le (model := geometry.model G) ctx (attemptShapes geometry.phaseWidth) _
    (294 + 12 * geometry.phaseWidth + geometry.phaseWidth *
      (5 + ((cardinality G : Nat) - 1 + cardinality G)) +
      ((cardinality G : Nat) - 1 + cardinality G)) ?_).trans ?_
  · intro inner cells distinct transport separated
    let refs := attemptRefs cells
    let localInputs := liftInputs inputs transport
    let candidate := CInputRef.storage refs.candidate.toCStorageRef
    let check := groupCheck (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
      (oracles := geometry.oracleModel) localInputs.generator localInputs.target candidate
      refs.powerEqualsTarget
    let choose := FirstAccepted.circuit (model := geometry.model G)
      ⟨.storage refs.acceptedCandidate.toCStorageRef, candidate⟩ (liftSelector selection transport)
    let floorCode := floorIntoCells (model := geometry.model G) localInputs.order
      (transport.liftInput sample) refs.inverseSuccess refs.candidate refs.reconstruction
    have floorBound : floorCode.size ≤ 12 * geometry.phaseWidth + 258 :=
      floorIntoCells_size_le (model := geometry.model G) localInputs.order
        (transport.liftInput sample) refs.inverseSuccess refs.candidate refs.reconstruction
    have selectBound : choose.size = 9 := firstAccepted_size _ _
    have groupBound := groupCheck_size_le
      (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
      (oracles := geometry.oracleModel) localInputs.generator localInputs.target candidate
      refs.powerEqualsTarget
    dsimp only at groupBound
    simp only [Nat.mul_one] at groupBound
    change 1 + (1 + floorCode.size + (1 + check.size + 3)) + choose.size ≤ _
    change check.size ≤ _ at groupBound
    omega
  · simp only [attemptShapes, List.length_cons, List.length_nil, recoveryArmSize,
      Nat.reduceAdd, le_refl]

private def recoverSize (countWidth capacity phaseWidth cardinality : Nat) : Nat :=
  7 + capacity * (recoveryArmSize phaseWidth cardinality + (4 * countWidth + 7))

/-- The complete recovery code includes each literal arm even when no paid round selects it. -/
lemma recover_size_le {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (samples : Fin capacity → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord geometry.phaseWidth))) :
    (recover inputs reads capacity samples output).size ≤
      recoverSize countWidth capacity geometry.phaseWidth (cardinality G) := by
  unfold recover recoverSize
  refine (withCells_size_le (model := geometry.model G) ctx (selectorShapes geometry.phaseWidth) _
    (3 + capacity * (recoveryArmSize geometry.phaseWidth (cardinality G) +
      (4 * countWidth + 7))) ?_).trans ?_
  · intro inner cells distinct transport separated
    let child (slot : Fin capacity) := recoverSample (liftInputs inputs transport)
      (transport.liftInput (samples slot)) (selectorRefs cells)
    let select := selectedSampling (liftRetryReads reads transport) capacity Fin.val child
    have bound : select.size ≤ 1 +
        capacity * (recoveryArmSize geometry.phaseWidth (cardinality G) +
          (4 * countWidth + 7)) :=
      selectedSampling_size_le (liftRetryReads reads transport) capacity
        (recoveryArmSize geometry.phaseWidth (cardinality G)) Fin.val child (fun slot => by
          exact recoverSample_size_le (liftInputs inputs transport)
            (transport.liftInput (samples slot)) (selectorRefs cells))
    change 1 + select.size + 1 ≤ _
    omega
  · change 4 + _ ≤ _
    omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
