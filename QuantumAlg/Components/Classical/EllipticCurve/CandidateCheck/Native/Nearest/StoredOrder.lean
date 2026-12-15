/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Semantics
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Runtime curve verification consumes the same measured nearest candidate -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open Execution
open CandidateCheck.Native
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity scalarWidth : Nat}

private def storedVerificationTail
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (PointEquality.Native.compareInto (.storage scalarResult.toCStorageRef)
      (EllipticCurve.Input.targetRef input) accepted)
    (.seq (BitWord.instruction (execution := model) (conjunctionOp inverseSuccess accepted))
      (BitWord.instruction (execution := model) (conjunctionOp reconstruction accepted)))

/-- Paid scalar verification reads the original field modulus, coefficient, generator and target. -/
def verifyStoredInto (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (candidate : CInputRef ctx (.unsignedWord scalarWidth))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (ScalarMul.Native.Runtime.Input.into input candidate scalarResult)
    (storedVerificationTail (model := model) input inverseSuccess reconstruction
      scalarResult accepted)

/-- Decode the measured sample using the original order and verify against the original points. -/
def recoverAndVerifyStored (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (FiniteCyclicDLP.RawRecovery.Nearest.storedSingleIntoCells
      (EllipticCurve.Input.orderRef input) sample inverseSuccess candidate reconstruction)
    (verifyStoredInto input (.storage candidate.toCStorageRef)
      (.storage inverseSuccess.toCStorageRef) (.storage reconstruction.toCStorageRef)
      scalarResult accepted)

variable {environment : model.Environment}

private def storedVerificationTailStep
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (store : Store ctx) :
    Store ctx × (storedVerificationTail (model := model) input
      inverseSuccess reconstruction scalarResult accepted).Path :=
  let compared := PointEquality.Native.compareStep (environment := environment)
    (.storage scalarResult.toCStorageRef) (EllipticCurve.Input.targetRef input) accepted store
  let certified := BitWord.instructionStep (execution := model)
    (conjunctionOp inverseSuccess accepted) compared.1
  let checked := BitWord.instructionStep (execution := model)
    (conjunctionOp reconstruction accepted) certified.1
  (checked.1, (compared.2, (certified.2, checked.2)))

private lemma storedVerificationTail_execute
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (storedVerificationTail (model := model) input
        inverseSuccess reconstruction scalarResult accepted).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := storedVerificationTailStep (environment := environment)
          input inverseSuccess reconstruction scalarResult accepted entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let target := EllipticCurve.Input.targetRef input
  let point := CInputRef.storage scalarResult.toCStorageRef
  let compare := PointEquality.Native.compareInto (model := model) point target accepted
  let firstOp := conjunctionOp inverseSuccess accepted
  let lastOp := conjunctionOp reconstruction accepted
  let first := BitWord.instruction (execution := model) firstOp
  let last := BitWord.instruction (execution := model) lastOp
  let stepFirst := BitWord.instructionStep (execution := model) firstOp
  let stepLast := BitWord.instructionStep (execution := model) lastOp
  refine (FiniteCyclicDLP.RawRecovery.Native.execute_preservingServiceSequence
    compare (first.seq last) (PointEquality.Native.compareStep (environment := environment)
      point target accepted) (fun before =>
        let a := stepFirst before
        let b := stepLast a.1
        (b.1, (a.2, b.2))) (PointEquality.Native.compareInto_execute
      (environment := environment) point target accepted) ?_ Reference state).trans ?_
  · intro reference history _ initial
    refine (FiniteCyclicDLP.RawRecovery.Native.execute_preservingServiceSequence
      (environment := environment) first last stepFirst stepLast
      (fun _ _ _ current => BitWord.bitWord_instruction_execute firstOp environment current)
      (fun _ _ _ current => BitWord.bitWord_instruction_execute lastOp environment current)
      reference initial).trans ?_
    apply ExecutionState.executionState_mapClassical_congr_decision
    intro entry
    rfl
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma storedVerificationTail_accepts_iff
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (store : Store ctx) (scalar : Nat)
    (valid : EllipticCurve.Input.valid witness (store.read input))
    (point : PointRepresents witness.curve (store.read (.storage scalarResult.toCStorageRef))
      (scalar • witness.instanceData.basePoint.toMathlib))
    (successFree : accepted.key ∉ inverseSuccess.storageKeys)
    (reconstructionFree : accepted.key ∉ reconstruction.storageKeys) :
    ((storedVerificationTailStep (environment := environment) input inverseSuccess
      reconstruction scalarResult accepted store).1.read (.storage accepted.toCStorageRef)).toBool =
      true ↔
      scalar • witness.instanceData.basePoint.toMathlib =
        witness.instanceData.targetPoint.toMathlib ∧
        (store.read inverseSuccess).toBool = true ∧ (store.read reconstruction).toBool = true := by
  let target := EllipticCurve.Input.targetRef input
  let source := CInputRef.storage scalarResult.toCStorageRef
  let compared := (PointEquality.Native.compareStep (environment := environment)
    source target accepted store).1
  let joined := compared.applyOp (conjunctionOp inverseSuccess accepted)
  have targetPoint : PointRepresents witness.curve (store.read target)
      witness.instanceData.targetPoint.toMathlib :=
    EllipticCurve.Input.valid_target witness valid
  have comparison : (compared.read (.storage accepted.toCStorageRef)).toBool = true ↔ _ :=
    (bit_true_iff _).trans (PointEquality.Native.compareInto_accepts_iff
      (environment := environment) witness.curve source target accepted store
      (scalar • witness.instanceData.basePoint.toMathlib) witness.instanceData.targetPoint.toMathlib
      point targetPoint)
  have inverseRead : compared.read inverseSuccess = store.read inverseSuccess :=
    PointEquality.Native.compareInto_preserves_read (environment := environment)
      source target accepted store inverseSuccess successFree
  have reconstructionRead : joined.read reconstruction = store.read reconstruction :=
    (Store.read_applyOp_of_not_mem_storageKeys compared (conjunctionOp inverseSuccess accepted)
      reconstruction reconstructionFree).trans
      (PointEquality.Native.compareInto_preserves_read (environment := environment)
        source target accepted store reconstruction reconstructionFree)
  change ((joined.applyOp (conjunctionOp reconstruction accepted)).read
    (.storage accepted.toCStorageRef)).toBool = true ↔ _
  rw [conjunction_read, reconstructionRead]
  change ((joined.read (.storage accepted.toCStorageRef)).toBool &&
    (store.read reconstruction).toBool) = true ↔ _
  rw [show joined.read (.storage accepted.toCStorageRef) = _ from
    conjunction_read inverseSuccess accepted compared]
  change (((compared.read (.storage accepted.toCStorageRef)).toBool &&
    (compared.read inverseSuccess).toBool) && (store.read reconstruction).toBool) = true ↔ _
  simp only [Bool.and_eq_true, inverseRead, comparison, and_assoc]


/-- Actual runtime verification returns the original group equation and both recovery flags. -/
lemma verifyStoredInto_actualRecord
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (candidate : CInputRef ctx (.unsignedWord scalarWidth))
    (inverseSuccess reconstruction : CInputRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (callerFree : scalarResult.key ∉ input.storageKeys)
    (candidateFree : scalarResult.key ∉ candidate.storageKeys)
    (scalarSuccessFree : scalarResult.key ∉ inverseSuccess.storageKeys)
    (scalarReconstructionFree : scalarResult.key ∉ reconstruction.storageKeys)
    (successFree : accepted.key ∉ inverseSuccess.storageKeys)
    (reconstructionFree : accepted.key ∉ reconstruction.storageKeys) :
    let code := verifyStoredInto (model := model) input candidate inverseSuccess reconstruction
      scalarResult accepted
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (((record before).1.1.read (.storage accepted.toCStorageRef)).toBool = true ↔
          (before.1.read candidate).toNat • witness.instanceData.basePoint.toMathlib =
              witness.instanceData.targetPoint.toMathlib ∧
            (before.1.read inverseSuccess).toBool = true ∧
            (before.1.read reconstruction).toBool = true) := by
  intro code
  obtain ⟨scalarRecord, scalarEquation, scalarCorrect⟩ :=
    ScalarMul.Native.Runtime.Input.into_solutionRecord (environment := environment)
      witness input candidate scalarResult callerFree candidateFree
  let firstCode := ScalarMul.Native.Runtime.Input.into (model := model) input candidate scalarResult
  let secondCode := storedVerificationTail (model := model) input inverseSuccess reconstruction
    scalarResult accepted
  let tailRecord := Circuit.preserveHiddenRecord
    (storedVerificationTailStep (environment := environment) input inverseSuccess reconstruction
      scalarResult accepted)
  refine ⟨Circuit.sequenceRecord firstCode secondCode scalarRecord tailRecord,
    Circuit.execute_sequenceRecord (environment := environment) firstCode secondCode
      scalarRecord tailRecord scalarEquation (fun reference {_} _ initial =>
        (storedVerificationTail_execute (environment := environment) input inverseSuccess
          reconstruction scalarResult accepted reference initial).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl)), ?_⟩
  intro before valid
  let selected := (before.1.read candidate).toNat
  let point := selected • witness.instanceData.basePoint.toMathlib
  let store := (scalarRecord before).1.1
  have frame : store = before.1.write scalarResult (encodePoint witness.curve point) :=
    scalarCorrect before valid
  have supported : EllipticCurve.Input.valid witness (store.read input) := by
    rwa [frame, Store.read_write_of_not_mem_storageKeys _ _ _ _ callerFree]
  have represents : PointRepresents witness.curve
      (store.read (.storage scalarResult.toCStorageRef)) point := by
    rw [frame, Store.read_write_same]
    exact encodePoint_represents witness.curve point
  have flags := storedVerificationTail_accepts_iff (environment := environment) witness input
    inverseSuccess reconstruction scalarResult accepted store selected supported represents
    successFree reconstructionFree
  change ((storedVerificationTailStep (environment := environment) input inverseSuccess
    reconstruction scalarResult accepted store).1.read (.storage accepted.toCStorageRef)).toBool =
    true ↔ _
  rw [flags, frame, Store.read_write_of_not_mem_storageKeys _ _ _ _ scalarSuccessFree,
    Store.read_write_of_not_mem_storageKeys _ _ _ _ scalarReconstructionFree]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
