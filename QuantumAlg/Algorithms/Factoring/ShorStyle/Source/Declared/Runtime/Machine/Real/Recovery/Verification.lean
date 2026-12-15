/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# The actual paid candidate verifier's complete returned factor word

The native range and division decision controls the original option pack.
Every accepted option contains the same candidate, whose bound against the
stored modulus makes its resize exact. The same paid final instructions
occur for the early, even-modulus and recovered-factor paths.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def packStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (packVerified (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (BitWord.instruction (execution := model) (resizeResult refs))
    (pack refs) (BitWord.instructionStep (execution := model) (resizeResult refs))
    (BitWord.instructionStep (execution := model) (packResult refs)) store

private lemma pack_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (packVerified (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := packStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (resizeResult refs))
    (pack refs) environment
    (BitWord.instructionStep (execution := model) (resizeResult refs))
    (BitWord.instructionStep (execution := model) (packResult refs))
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (resizeResult refs)
      environment initial)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (packResult refs)
      environment initial) Reference state

/-- The complete verification and pack retains both genuine chronological path records. -/
def verifyStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (verifyAndPack (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (PaidVerification.code (model := model) (verification refs))
    (packVerified refs) (PaidVerification.step (model := model) (verification refs))
    (packStep refs) store

/-- The sole execution has the paid verifier's complete Store and Reference result. -/
lemma verify_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (verifyAndPack (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := verifyStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (PaidVerification.code (model := model) (verification refs)) (packVerified refs)
    environment (PaidVerification.step (model := model) (verification refs)) (packStep refs)
    (fun reference _ _ initial => PaidVerification.code_execute (verification refs)
      (environment := environment) reference initial)
    (pack_execute refs environment) Reference state

private lemma pack_result (refs : Refs ctx width) (store : Store ctx)
    (separate : refs.resultWord.key ∉ (read refs.accepted).storageKeys) :
    ((packStep (model := model) refs store).1.read (read refs.output)) =
      if (store.read (read refs.accepted)).toBool then
        .optionSome (CShape.wordOfNat width (store.read (read refs.candidate)).toNat)
      else .optionNone := by
  let resized := store.applyOp (resizeResult refs)
  have tag : resized.read (read refs.accepted) = store.read (read refs.accepted) :=
    Store.read_applyOp_of_not_mem_storageKeys store (resizeResult refs) _ separate
  have payload : resized.read (read refs.resultWord) =
      CShape.wordOfNat width (store.read (read refs.candidate)).toNat :=
    Store.read_applyOp_output store (resizeResult refs)
  refine (Store.read_applyOp_output resized (packResult refs)).trans ?_
  change CShape.packOption (.product (resized.read (read refs.accepted))
    (resized.read (read refs.resultWord))) = _
  rw [tag, payload]
  cases store.read (read refs.accepted) with
  | bit value => cases value <;> rfl

/-- The actual returned factor is present exactly when the stored candidate passes both checks. -/
lemma verify_result (refs : Refs ctx width) (store : Store ctx)
    (separated : PaidVerification.Separation (verification refs))
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (one : (store.read (read refs.one)).toNat = 1)
    (zero : (store.read (read refs.zero)).toNat = 0) :
    ((verifyStep (model := model) refs store).1.read (read refs.output)) =
      if 1 < (store.read (read refs.candidate)).toNat ∧
        (store.read (read refs.candidate)).toNat < (store.read refs.modulus).toNat ∧
        (store.read refs.modulus).toNat % (store.read (read refs.candidate)).toNat = 0 then
        .optionSome (CShape.wordOfNat width (store.read (read refs.candidate)).toNat)
      else .optionNone := by
  let verified := (PaidVerification.step (model := model) (verification refs) store).1
  have tag := PaidVerification.accepted (model := model) (verification refs) separated store
    one zero
  have candidate := PaidVerification.preserves (model := model) (verification refs) store
    (read refs.candidate) (fun present => separated.lowerFree (List.mem_append_left _ present))
    (fun present => separated.upperFree (List.mem_append_left _ present)) divisionCandidate
  refine (pack_result (model := model) refs verified resultAccepted).trans ?_
  change (verified.read (read refs.accepted)).toBool = decide (
    1 < (store.read (read refs.candidate)).toNat ∧
      (store.read (read refs.candidate)).toNat < (store.read refs.modulus).toNat ∧
      (store.read refs.modulus).toNat % (store.read (read refs.candidate)).toNat = 0) at tag
  change verified.read (read refs.candidate) = _ at candidate
  rw [tag, candidate]
  by_cases valid : 1 < (store.read (read refs.candidate)).toNat ∧
    (store.read (read refs.candidate)).toNat < (store.read refs.modulus).toNat ∧
    (store.read refs.modulus).toNat % (store.read (read refs.candidate)).toNat = 0 <;> simp [valid]

/-- Every actual returned word equals one of the declared prime factors without truncation. -/
lemma verify_sound {N : Nat} (refs : Refs ctx width) (store : Store ctx)
    (separated : PaidVerification.Separation (verification refs))
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (one : (store.read (read refs.one)).toNat = 1)
    (zero : (store.read (read refs.zero)).toNat = 0)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (fits : N ≤ 2 ^ width)
    (modulus : (store.read refs.modulus).toNat = N) (result : Fin (2 ^ width))
    (present : ((verifyStep (model := model) refs store).1.read (read refs.output)) =
      .optionSome (.unsignedWord result)) :
    result.val = declared.leftFactor ∨ result.val = declared.rightFactor := by
  let candidate := (store.read (read refs.candidate)).toNat
  have output := verify_result (model := model) refs store separated divisionCandidate
    resultAccepted one zero
  rw [present, modulus] at output
  change CShape.Value.optionSome (.unsignedWord result) =
    (if 1 < candidate ∧ candidate < N ∧ N % candidate = 0 then
      .optionSome (CShape.wordOfNat width candidate) else .optionNone) at output
  split at output
  · rename_i valid
    have encoded := congrArg CShape.Value.toNat (CShape.Value.optionSome.inj output)
    have roundTrip : (CShape.wordOfNat width candidate).toNat = candidate := by
      rw [CShape.wordOfNat_val]
      change candidate % 2 ^ width = candidate
      exact Nat.mod_eq_of_lt (valid.2.1.trans_le fits)
    have decoded : result.val = candidate := encoded.trans roundTrip
    rw [decoded]
    exact declared.nontrivial_factor_eq_declared (Nat.dvd_of_mod_eq_zero valid.2.2)
      valid.1 valid.2.1
  · cases output

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
