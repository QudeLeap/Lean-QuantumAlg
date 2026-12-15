/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Coordinates
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Classical
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Native event coordinates of the actual stored-order checker -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open Execution
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery
open OffsetPoint.Runtime (scalar_operations)

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity scalarWidth : Nat}
  (focus : Resource.Event model)
  (outside : ∀ coordinate, focus ≠ .classicalOperation coordinate)

omit [BitWord.Selected model] in
private lemma seq_zero_count {middle final : RuntimeCtx model.kind}
    (first : Circuit model ctx middle) (last : Circuit model middle final)
    (left : ∀ path, ResourcePool.count focus (first.resourcePool path) = 0)
    (right : ∀ path, ResourcePool.count focus (last.resourcePool path) = 0)
    (path : (first.seq last).Path) :
    ResourcePool.count focus ((first.seq last).resourcePool path) = 0 :=
  (Circuit.resourcePool_count_seq first last focus path).trans
    (congrArg₂ Nat.add (left path.1) (right path.2))

include outside in
private lemma scalar_count_zero
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth)) (output : CWriteRef ctx (PointShape width))
    (path : (ScalarMul.Native.Runtime.Input.into (model := model) input scalar output).Path) :
    ResourcePool.count focus
      ((ScalarMul.Native.Runtime.Input.into (model := model)
        input scalar output).resourcePool path) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro present
  have upper := ScalarMul.Native.Runtime.Input.into_pool_le input scalar output path
  obtain ⟨coordinate, event⟩ := scalar_operations (model := model) width scalarWidth focus
    (Multiset.mem_of_le upper present)
  exact outside coordinate event

include outside in
private lemma comparison_count_zero (first last : CInputRef ctx (PointShape width))
    (out : CWriteRef ctx .bit)
    (path : (PointEquality.Native.compareInto (model := model) first last out).Path) :
    ResourcePool.count focus
      ((PointEquality.Native.compareInto (model := model) first last out).resourcePool path) =
        0 := by
  rw [PointEquality.Native.compareInto_resourcePool]
  simp [PointEquality.coreEnvelope, PointEquality.coreTrace,
    ResourcePool.count, ResourcePool.ofList, outside]

include outside in
private lemma conjunction_count_zero (read : CInputRef ctx .bit) (out : CWriteRef ctx .bit)
    (path : (BitWord.instruction (execution := model) (conjunctionOp read out)).Path) :
    ResourcePool.count focus
      ((BitWord.instruction (execution := model) (conjunctionOp read out)).resourcePool path) =
        0 := by
  change ResourcePool.count focus (ResourcePool.ofList
    ((BitWord.instruction (execution := model) (conjunctionOp read out)).eventTrace path)) = 0
  rw [BitWord.bitWord_instruction_eventTrace]
  simp [ResourcePool.ofList, ResourcePool.count, outside]

include outside in
private lemma stored_verification_count_zero
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (candidate : CInputRef ctx (.unsignedWord scalarWidth))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (path : (verifyStoredInto (model := model) input candidate inverseSuccess reconstruction
      scalarResult accepted).Path) :
    ResourcePool.count focus
      ((verifyStoredInto (model := model) input candidate inverseSuccess reconstruction
        scalarResult accepted).resourcePool path) = 0 := by
  let multiplied :=
    ScalarMul.Native.Runtime.Input.into (model := model) input candidate scalarResult
  let comparison := PointEquality.Native.compareInto (model := model)
    (.storage scalarResult.toCStorageRef) (EllipticCurve.Input.targetRef input) accepted
  let confirmed := BitWord.instruction (execution := model) (conjunctionOp inverseSuccess accepted)
  let checked := BitWord.instruction (execution := model) (conjunctionOp reconstruction accepted)
  exact seq_zero_count focus multiplied (comparison.seq (confirmed.seq checked))
    (scalar_count_zero focus outside input candidate scalarResult)
    (seq_zero_count focus comparison (confirmed.seq checked)
      (comparison_count_zero focus outside _ _ _)
      (seq_zero_count focus confirmed checked
        (conjunction_count_zero focus outside inverseSuccess accepted)
        (conjunction_count_zero focus outside reconstruction accepted))) path

include outside in
/-- The original paid recovery and verification are both entirely classical. -/
lemma stored_checker_count_zero
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (path : (recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted).Path) :
    ResourcePool.count focus
      ((recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
        reconstruction scalarResult accepted).resourcePool path) = 0 :=
  seq_zero_count focus _ _
    (QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.stored_recovery_count_zero
      focus outside (EllipticCurve.Input.orderRef input)
      sample inverseSuccess candidate reconstruction)
    (stored_verification_count_zero focus outside input (.storage candidate.toCStorageRef)
      (.storage inverseSuccess.toCStorageRef) (.storage reconstruction.toCStorageRef)
      scalarResult accepted) path


end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
