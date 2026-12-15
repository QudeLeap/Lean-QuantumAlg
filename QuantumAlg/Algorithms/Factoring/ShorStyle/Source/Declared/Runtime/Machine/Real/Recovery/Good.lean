/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Selection

/-!
# Good counted units succeed on the actual paid half-order branch

The actual shift and stored-input modular power lead to the widened left
GCD that passes both paid checks. The selected output word is one of the
declared factors, with the same left-first behavior as the source.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

/-- The half-power scratch writes preserve the actual verifier's operands. -/
structure PowerFrame {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) : Prop where
  halfModulus : refs.halfOrder.key ∉ refs.modulus.storageKeys
  powerModulus : refs.halfPower.key ∉ refs.modulus.storageKeys
  halfOne : refs.halfOrder.key ∉ (read refs.one).storageKeys
  powerOne : refs.halfPower.key ∉ (read refs.one).storageKeys
  halfZero : refs.halfOrder.key ∉ (read refs.zero).storageKeys
  powerZero : refs.halfPower.key ∉ (read refs.zero).storageKeys

/-- A counted good unit produces its exact reduced half-power GCD as the real returned option. -/
lemma halfOrder_good {N : Nat} (refs : Refs ctx width)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (sourceBase : ClassicalAlgorithms.Modular.Residue spec)
    (order : Fin (2 ^ orderWidth width)) (store : Store ctx)
    (powerFrame : PowerFrame refs) (selectionFrame : SelectionFrame refs)
    (verifiedSeparate : PaidVerification.Separation (verification refs))
    (baseFree : refs.halfOrder.key ∉ (read refs.base).storageKeys)
    (candidateFree : refs.candidate.key ∉ (operands refs).storageKeys)
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (one : (store.read (read refs.one)).toNat = 1) (zero : (store.read (read refs.zero)).toNat = 0)
    (actualModulus : store.read refs.modulus = .unsignedWord spec.extendedWord)
    (actualBase : store.read (read refs.base) = .canonicalResidue sourceBase.toWord)
    (actualOrder : store.read (.second (read refs.expandedOrder)) = .unsignedWord order)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (odd : ¬ Even N)
    (unit : (ZMod N)ˣ) (good : unit ∈ declared.goodEventUnits)
    (sameModulus : spec.modulus = N) (sameBase : sourceBase.val = Probability.sampledBase unit)
    (sameOrder : order.val = orderOf unit) :
    let value := Probability.sampledBase unit ^ (orderOf unit / 2) % N
    let divisor := Nat.gcd (value - 1) N
    ((halfOrderStep (model := model) refs store).1.read (read refs.output)) =
      .optionSome (CShape.wordOfNat width divisor) ∧
      (divisor = declared.leftFactor ∨ divisor = declared.rightFactor) := by
  let powered := (powerPrefixStep (model := model) refs store).1
  let selected := (adjacentGCDStep (model := model) refs false powered).1
  let value := Probability.sampledBase unit ^ (orderOf unit / 2) % N
  let divisor := Nat.gcd (value - 1) N
  have storedPower : (powered.read (read refs.halfPower)).toNat = value := by
    have law := powerPrefix_result (model := model) refs spec sourceBase order store
      powerFrame.halfModulus baseFree actualModulus actualBase actualOrder
    rw [sameBase, sameOrder, sameModulus] at law
    exact law
  have originalModulus : (store.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat actualModulus).trans sameModulus
  have poweredModulus : (powered.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (powerPrefix_read_other (model := model) refs store
      refs.modulus powerFrame.halfModulus powerFrame.powerModulus)).trans originalModulus
  have selectedModulus : (selected.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false powered
      refs.modulus selectionFrame.adjacentModulus selectionFrame.candidateModulus)).trans
      poweredModulus
  have selectedOne : (selected.read (read refs.one)).toNat = 1 :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false powered
      (read refs.one) selectionFrame.adjacentOne selectionFrame.candidateOne)).trans
      ((congrArg CShape.Value.toNat (powerPrefix_read_other (model := model) refs store
        (read refs.one) powerFrame.halfOne powerFrame.powerOne)).trans one)
  have selectedZero : (selected.read (read refs.zero)).toNat = 0 :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false powered
      (read refs.zero) selectionFrame.adjacentZero selectionFrame.candidateZero)).trans
      ((congrArg CShape.Value.toNat (powerPrefix_read_other (model := model) refs store
        (read refs.zero) powerFrame.halfZero powerFrame.powerZero)).trans zero)
  have candidate : (selected.read (read refs.candidate)).toNat = divisor := by
    have actual := adjacentGCD_result (model := model) refs false powered
      selectionFrame.adjacentModulus candidateFree
    rw [storedPower, poweredModulus] at actual
    simpa only [Bool.false_eq_true, ↓reduceIte] using actual
  have passes : 1 < divisor ∧ divisor < N ∧ N % divisor = 0 :=
    good_left_residue declared odd unit good
  have valid : 1 < (selected.read (read refs.candidate)).toNat ∧
      (selected.read (read refs.candidate)).toNat < (selected.read refs.modulus).toNat ∧
      (selected.read refs.modulus).toNat % (selected.read (read refs.candidate)).toNat = 0 := by
    rw [candidate, selectedModulus]
    exact passes
  have result := select_left_result (model := model) refs powered verifiedSeparate
    divisionCandidate resultAccepted selectedOne selectedZero valid
  change _ = CShape.Value.optionSome
    (CShape.wordOfNat width (selected.read (read refs.candidate)).toNat)
    at result
  rw [candidate] at result
  exact ⟨result, declared.nontrivial_factor_eq_declared
    (Nat.dvd_of_mod_eq_zero passes.2.2) passes.1 passes.2.1⟩

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
