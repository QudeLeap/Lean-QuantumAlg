/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Control

/-!
# Actual paid even-semiprime result

The least significant stored modulus bit selects the fixed even arm.
The real constant word and paid range and remainder test return the
declared factor two independently of the measured phase.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

omit [BitWord.Selected model] in
private lemma even_read (value : CShape.Word (width + 1)) (evenValue : Even value.toNat) :
    (value.wordBitGet (Fin.last width)).toBool = false := by
  have computed := FactorRecovery.NativeFactorTail.evenOrder_eval value
  rw [decide_eq_true evenValue] at computed
  cases low : value.wordBitGet (Fin.last width) with
  | bit value =>
    cases value
    · rfl
    · rw [low] at computed
      have impossible : false = true := computed
      cases impossible

/-- The real even arm writes factor two after checking the actual stored modulus. -/
lemma code_even_result {N : Nat} (refs : Refs ctx width)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (evenValue : Even N)
    (fits : N ≤ 2 ^ width) (store : Store ctx)
    (represented : (store.read refs.modulus).toNat = N)
    (zeroModulus : refs.zero.key ∉ refs.modulus.storageKeys)
    (oneModulus : refs.one.key ∉ refs.modulus.storageKeys)
    (oneZero : refs.one.key ∉ (read refs.zero).storageKeys)
    (candidateModulus : refs.candidate.key ∉ refs.modulus.storageKeys)
    (candidateOne : refs.candidate.key ∉ (read refs.one).storageKeys)
    (candidateZero : refs.candidate.key ∉ (read refs.zero).storageKeys)
    (separated : PaidVerification.Separation (verification refs))
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys) :
    ((step (model := model) refs store).1.read (read refs.output)) =
      .optionSome (CShape.wordOfNat width 2) := by
  let initial := initializedStore (model := model) refs store
  let loaded := (literalStep (model := model) refs.candidate 2 initial).1
  have modulus : (initial.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (initialized_read_other (model := model) refs store
      refs.modulus zeroModulus oneModulus)).trans represented
  have low : (initial.read (.wordBitGet refs.modulus (Fin.last width))).toBool = false :=
    even_read (initial.read refs.modulus) (by rwa [modulus])
  have chosen : (step (model := model) refs store).1 =
      (verifyStep (model := model) refs loaded).1 := by
    change (Circuit.ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
      (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs) initial).1 = _
    refine (Circuit.ifBitStoreRecord_store (.wordBitGet refs.modulus (Fin.last width))
      (oddBranch (model := model) refs) (even refs) (oddStep refs) (evenStep refs) initial).trans ?_
    rw [low, ite_eq_right Bool.false_ne_true]
    rfl
  have loadedRead {shape : CShape} (observed : CInputRef ctx shape)
      (free : refs.candidate.key ∉ observed.storageKeys) :
      loaded.read observed = initial.read observed :=
    ConstantWord.constantWord_fold_read_other (model := model) refs.candidate
      (List.ofFn (ConstantWord.constantBits (width + 1) 2)) observed free initial
  have actualModulus : (loaded.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (loadedRead refs.modulus candidateModulus)).trans modulus
  have actual := initialized_constants (model := model) refs store oneZero
  have actualOne : (loaded.read (read refs.one)).toNat = 1 :=
    (congrArg CShape.Value.toNat (loadedRead (read refs.one) candidateOne)).trans actual.1
  have actualZero : (loaded.read (read refs.zero)).toNat = 0 :=
    (congrArg CShape.Value.toNat (loadedRead (read refs.zero) candidateZero)).trans actual.2
  have space : 2 < 2 ^ (width + 1) :=
    (declared.modulus_gt_two.trans_le fits).trans
      (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self width))
  have candidate : (loaded.read (read refs.candidate)).toNat = 2 :=
    (ConstantWord.constantWord_read (model := model) refs.candidate 2 initial).trans
      (Nat.mod_eq_of_lt space)
  have result := verify_result (model := model) refs loaded separated divisionCandidate
    resultAccepted actualOne actualZero
  rw [candidate, actualModulus] at result
  rw [chosen]
  exact result.trans (ite_eq_left ⟨by decide, declared.modulus_gt_two,
    Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp evenValue)⟩)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
