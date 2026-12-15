/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all
  QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Acceptance

/-! # The original deterministic verifier preserves reads disjoint from its five destinations. -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open QuantumAlg.Execution ClassicalRoutines.FiniteCyclicDLP.RawRecovery

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity scalarWidth : Nat}
  (environment : model.Environment) (witness : EllipticCurve.Input.Witness width capacity)
  (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
  (candidate : CInputRef ctx (.unsignedWord scalarWidth))
  (inverseSuccess reconstruction : CInputRef ctx .bit)
  (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)

private lemma verification_tail_retains_observed_read {shape : CShape}
    (observed : CInputRef ctx shape) (store : Store ctx)
    (free : accepted.key ∉ observed.storageKeys) :
    (storedVerificationTailStep (environment := environment) input inverseSuccess reconstruction
      scalarResult accepted store).1.read observed = store.read observed := by
  let point := CInputRef.storage scalarResult.toCStorageRef
  let target := EllipticCurve.Input.targetRef input
  let compared := (PointEquality.Native.compareStep (environment := environment)
    point target accepted store).1
  let first := conjunctionOp inverseSuccess accepted
  let last := conjunctionOp reconstruction accepted
  change (((compared.applyOp first).applyOp last).read observed) = store.read observed
  exact (Store.read_applyOp_of_not_mem_storageKeys (compared.applyOp first) last observed
    free).trans
    ((Store.read_applyOp_of_not_mem_storageKeys compared first observed free).trans
      (PointEquality.Native.compareInto_preserves_read (environment := environment)
        point target accepted store observed free))

-- The multiplication and verifier record proofs compose dependent execution paths.
private lemma verifier_retains_observed_read {shape : CShape}
    (observed : CInputRef ctx shape)
    (scalarFree : scalarResult.key ∉ input.storageKeys)
    (scalarObserved : scalarResult.key ∉ observed.storageKeys)
    (acceptedObserved : accepted.key ∉ observed.storageKeys)
    (operandFree : scalarResult.key ∉ candidate.storageKeys) :
    let code := verifyStoredInto (model := model) input candidate inverseSuccess reconstruction
      scalarResult accepted
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ original, EllipticCurve.Input.valid witness (original.1.read input) →
        (record original).1.1.read observed = original.1.read observed := by
  let multiply := ScalarMul.Native.Runtime.Input.into (model := model) input candidate scalarResult
  let verify := storedVerificationTail (model := model) input inverseSuccess reconstruction
    scalarResult accepted
  obtain ⟨actual, equation, writes⟩ :=
    ScalarMul.Native.Runtime.Input.into_solutionRecord (environment := environment)
      witness input candidate scalarResult scalarFree operandFree
  let finish := Circuit.preserveHiddenRecord
    (storedVerificationTailStep (environment := environment) input inverseSuccess reconstruction
      scalarResult accepted)
  refine ⟨Circuit.sequenceRecord multiply verify actual finish,
    Circuit.execute_sequenceRecord (environment := environment) multiply verify actual finish
      equation (fun reference {_} _ state =>
        (storedVerificationTail_execute (environment := environment) input inverseSuccess
          reconstruction scalarResult accepted reference state).trans
            (ExecutionState.executionState_mapClassical_congr _ rfl)), ?_⟩
  intro original valid
  change (storedVerificationTailStep (environment := environment) input inverseSuccess
    reconstruction scalarResult accepted (actual original).1.1).1.read observed =
      original.1.read observed
  rw [verification_tail_retains_observed_read environment input inverseSuccess reconstruction
    scalarResult accepted observed _ acceptedObserved, writes original valid]
  exact Store.read_write_of_not_mem_storageKeys _ _ _ _ scalarObserved

end

noncomputable section

open QuantumAlg.Execution ClassicalRoutines.FiniteCyclicDLP.RawRecovery

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

-- The paid recovery and verifier proofs share the complete native path record.
private lemma recover_and_verify_retains_observed_read
    {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width capacity : Nat} {shape : CShape}
    (environment : model.Environment) (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (observed : CInputRef ctx shape)
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (ok : CWriteRef ctx .bit) (selected : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruct : CWriteRef ctx .bit) (output : CWriteRef ctx (PointShape width))
    (decision : CWriteRef ctx .bit)
    (free : storedCheckFree input ok selected reconstruct output decision)
    (protectedKeys : ∀ key ∈ [ok.key, selected.key, reconstruct.key, output.key, decision.key],
      key ∉ observed.storageKeys) :
    let code := recoverAndVerifyStored (model := model) input sample ok selected reconstruct
      output decision
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ original, EllipticCurve.Input.valid witness (original.1.read input) →
        (record original).1.1.read observed = original.1.read observed := by
  intro code
  let spec := storedRecoveryModulus witness
  let order := EllipticCurve.Input.orderRef input
  let selectedInput := CInputRef.storage selected.toCStorageRef
  let okInput := CInputRef.storage ok.toCStorageRef
  let matchesInput := CInputRef.storage reconstruct.toCStorageRef
  let decode := FiniteCyclicDLP.RawRecovery.Nearest.storedSingleIntoCells (model := model)
    order sample ok selected reconstruct
  let verify := verifyStoredInto (model := model) input selectedInput okInput matchesInput
    output decision
  obtain ⟨decoded, decodeEquation, decodeCorrect⟩ :=
    FiniteCyclicDLP.RawRecovery.Nearest.storedSingleIntoCells_actualRecord
      (environment := environment) spec order sample ok selected reconstruct
  obtain ⟨distinct, callerFree⟩ := free
  have candidateFree : output.key ∉ selectedInput.storageKeys := by
    change ¬List.Mem output.key [selected.key]
    intro equal
    have identity := List.mem_singleton.mp equal
    simp [identity] at distinct
  obtain ⟨checked, checkEquation, checkPreserves⟩ :=
    verifier_retains_observed_read environment witness input selectedInput okInput matchesInput
      output decision observed (callerFree _ (by simp)) (protectedKeys _ (by simp))
      (protectedKeys _ (by simp)) candidateFree
  refine ⟨Circuit.sequenceRecord decode verify decoded checked,
    Circuit.execute_sequenceRecord (environment := environment) decode verify decoded checked
      decodeEquation checkEquation, ?_⟩
  intro original legal
  have keepsInput := (decodeCorrect original).1 input (callerFree _ (by simp))
    (callerFree _ (by simp)) (callerFree _ (by simp))
  have keepsRead := (decodeCorrect original).1 observed (protectedKeys _ (by simp))
    (protectedKeys _ (by simp)) (protectedKeys _ (by simp))
  have decodedLegal : EllipticCurve.Input.valid witness ((decoded original).1.1.read input) :=
    keepsInput.symm ▸ legal
  exact (checkPreserves (decoded original).1 decodedLegal).trans keepsRead

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
