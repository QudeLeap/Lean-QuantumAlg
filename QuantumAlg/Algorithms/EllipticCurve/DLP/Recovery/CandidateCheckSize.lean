/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Batch
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Size
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Size.Raw
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # The complete original raw recovery, affine verification, and first-selection syntax -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

private lemma scalarSlot_size (curve : CurveSpec width)
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) :
    (ScalarMul.Native.scalarSlot (model := model) curve bits point output index).size =
      272 * width + 1651 := by
  change 1 + (Add.Native.addInto (model := model) curve _ _ _).size +
    (1 + (Add.Native.addInto (model := model) curve _ _ _).size + 1) = _
  rw [Add.Native.addInto_size, Add.Native.addInto_size]
  omega

private lemma scalarInto_size_le (curve : CurveSpec width)
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width)) :
    (ScalarMul.Native.scalarInto (model := model) curve bits point output).size ≤
      8 + scalarWidth * (272 * width + 1652) := by
  have folded := Circuit.forRange_size_le scalarWidth (272 * width + 1651)
    (ScalarMul.Native.scalarSlot (model := model) curve bits point output)
    (fun index => (scalarSlot_size curve bits point output index).le)
  have slotBudget : 272 * width + 1651 + 1 = 272 * width + 1652 := by omega
  rw [slotBudget] at folded
  change 7 + (ScalarMul.Native.scalarFold (model := model) curve bits point output).size ≤ _
  unfold ScalarMul.Native.scalarFold
  calc
    _ ≤ 7 + (1 + scalarWidth * (272 * width + 1652)) := Nat.add_le_add_left folded 7
    _ = _ := by omega

private lemma compareInto_size (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx .bit) :
    (PointEquality.Native.compareInto (model := model) left right output).size = 22 := by
  unfold PointEquality.Native.compareInto
  exact withCells_size ctx (PointEquality.Native.scratchShapes width) _ 17
    (by intro inner cells distinct transport separated; rfl)

private lemma verification_size_le (curve : CurveSpec width)
    (candidate : CInputRef ctx (.unsignedWord scalarWidth))
    (base target : CInputRef ctx (PointShape width))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) :
    (verifyInto (model := model) curve candidate base target inverseSuccess reconstruction
      scalarResult accepted).size ≤
      37 + scalarWidth * (272 * width + 1652) := by
  have scalar := scalarInto_size_le (model := model) curve (candidateBits candidate)
    base scalarResult
  have check := compareInto_size (model := model) (.storage scalarResult.toCStorageRef)
    target accepted
  rw [verifyInto, Circuit.forRange_size]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 5 + ((ScalarMul.Native.scalarInto (model := model) curve (candidateBits candidate)
    base scalarResult).size +
        ((PointEquality.Native.compareInto (model := model)
          (.storage scalarResult.toCStorageRef) target accepted).size + (1 + (1 + 0)))) ≤ _
  omega

private lemma firstSelection_size (inputs : FirstAccepted.Inputs ctx scalarWidth)
    (accepted : CWriteRef ctx .bit) (selected : CWriteRef ctx (.unsignedWord scalarWidth)) :
    (FirstAccepted.withSelection (model := model) inputs accepted selected).size = 11 := by
  unfold FirstAccepted.withSelection
  exact withCells_size ctx [.bit, .bit] _ 9 (by
    intro inner cells _distinct transport _separated
    exact FiniteCyclicDLP.Binary.Runtime.firstAccepted_size _ _)

/-- The real seven-cell check charges all stored candidate-search and acceptance operations. -/
lemma persistentAttempt_size_le (curve : CurveSpec width) (modulus : ModulusSpec scalarWidth)
    (sample : CInputRef ctx (.fixedVector (scalarWidth + scalarWidth) (.finite 2)))
    (base target : CInputRef ctx (PointShape width)) :
    (persistentAttempt (model := model) curve modulus sample base target).size ≤
      scalarWidth * (272 * width + 1672) + 274 := by
  unfold persistentAttempt attemptInto recoveryInto
  simp only [Circuit.circuit_seq_size]
  have recovery := FiniteCyclicDLP.OrderRecovery.Native.raw_recovery_size_le (model := model)
    modulus (persistentInput width scalarWidth sample)
    (persistentInverseSuccess ctx width scalarWidth) (persistentCandidate ctx width scalarWidth)
    (persistentReconstruction ctx width scalarWidth)
  have verify := verification_size_le (model := model) curve
    (.storage (persistentCandidate ctx width scalarWidth).toCStorageRef)
    (persistentInput width scalarWidth base) (persistentInput width scalarWidth target)
    (.storage (persistentInverseSuccess ctx width scalarWidth).toCStorageRef)
    (.storage (persistentReconstruction ctx width scalarWidth).toCStorageRef)
    (persistentScalar ctx width scalarWidth) (persistentTargetAccepted ctx width scalarWidth)
  rw [firstSelection_size, Nat.mul_add]
  rw [Nat.mul_add] at verify
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native
