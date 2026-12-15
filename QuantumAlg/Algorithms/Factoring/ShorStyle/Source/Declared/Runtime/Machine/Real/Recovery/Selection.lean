/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Adjacent
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Verification
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Power
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Mathematics

/-!
# Original left-first paid factor selection on the genuine recovery record

A stored left-candidate pass uses its actual result. A failed left check runs
the fixed right candidate and the same paid verifier. The two complete
children preserve all surviving Reference and chronological record entries.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private abbrev rightCandidate (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (adjacentGCD refs true) (verifyAndPack refs)

private abbrev rightStep (refs : Refs ctx width) :=
  Circuit.sequenceStoreRecord (adjacentGCD (model := model) refs true)
    (verifyAndPack refs) (adjacentGCDStep refs true) (verifyStep refs)

private abbrev afterCheck (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (read refs.accepted) (packVerified refs) (rightCandidate refs)

private abbrev afterCheckStep (refs : Refs ctx width) :=
  Circuit.ifBitStoreRecord (read refs.accepted) (packVerified (model := model) refs)
    (rightCandidate refs) (packStep refs) (rightStep (model := model) refs)

private lemma afterCheck_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (afterCheck (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := afterCheckStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine Circuit.execute_ifBitStoreRecord (read refs.accepted) (packVerified refs)
    (rightCandidate refs) environment (packStep refs) (rightStep (model := model) refs)
    (pack_execute refs environment) ?_ Reference state
  intro reference history _ current
  exact Circuit.execute_sequenceStoreRecord (adjacentGCD (model := model) refs true)
    (verifyAndPack refs) environment (adjacentGCDStep refs true) (verifyStep refs)
    (adjacentGCD_execute refs true environment) (verify_execute refs environment)
    reference current

/-- Complete chronological selection record, including the actually chosen verified arm. -/
def selectStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (selectFactor (model := model) refs).Path :=
  let left := adjacentGCDStep (model := model) refs false store
  let verified := PaidVerification.step (model := model) (verification refs) left.1
  let chosen := afterCheckStep (model := model) refs verified.1
  (chosen.1, (left.2, (verified.2, chosen.2)))

/-- Native left-first candidate selection preserves all original Reference matrix entries. -/
lemma select_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectFactor (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := selectStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let verifier := PaidVerification.code (model := model) (verification refs)
  let checkStep := PaidVerification.step (model := model) (verification refs)
  let tail := Circuit.sequenceStoreRecord verifier (afterCheck refs) checkStep
    (afterCheckStep refs)
  refine Circuit.execute_sequenceStoreRecord (adjacentGCD (model := model) refs false)
    (.seq verifier (afterCheck refs)) environment (adjacentGCDStep refs false) tail
    (adjacentGCD_execute refs false environment) ?_ Reference state
  intro reference history _ input
  exact Circuit.execute_sequenceStoreRecord verifier (afterCheck refs) environment checkStep
    (afterCheckStep refs) (fun localReference _ _ current =>
      PaidVerification.code_execute (verification refs) (environment := environment)
        localReference current) (afterCheck_execute refs environment) reference input

/-- The same actual stored half power feeds the genuine candidate selector. -/
def halfOrderStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (halfOrder (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (powerPrefix (model := model) refs)
    (selectFactor refs) (powerPrefixStep refs) (selectStep refs) store

/-- Full deterministic half-order execution uses the same actual power and selection record. -/
lemma halfOrder_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (halfOrder (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := halfOrderStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord (powerPrefix (model := model) refs)
    (selectFactor refs) environment (powerPrefixStep refs) (selectStep refs)
    (powerPrefix_execute refs environment) (select_execute refs environment) Reference state

/-- If the real left candidate passes both checks, its own paid result is the final option. -/
lemma select_left_result (refs : Refs ctx width) (store : Store ctx)
    (separated : PaidVerification.Separation (verification refs))
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (one : ((adjacentGCDStep (model := model) refs false store).1.read (read refs.one)).toNat = 1)
    (zero : ((adjacentGCDStep (model := model) refs false store).1.read (read refs.zero)).toNat = 0)
    (valid : let left := (adjacentGCDStep (model := model) refs false store).1
      let candidate := (left.read (read refs.candidate)).toNat
      let modulus := (left.read refs.modulus).toNat
      1 < candidate ∧ candidate < modulus ∧ modulus % candidate = 0) :
    let left := (adjacentGCDStep (model := model) refs false store).1
    ((selectStep (model := model) refs store).1.read (read refs.output)) =
      .optionSome (CShape.wordOfNat width (left.read (read refs.candidate)).toNat) := by
  let left := (adjacentGCDStep (model := model) refs false store).1
  let verified := (PaidVerification.step (model := model) (verification refs) left).1
  let candidate := (left.read (read refs.candidate)).toNat
  let modulus := (left.read refs.modulus).toNat
  have checked := PaidVerification.accepted (model := model) (verification refs) separated
    left one zero
  change (verified.read (read refs.accepted)).toBool =
    decide (1 < candidate ∧ candidate < modulus ∧ modulus % candidate = 0) at checked
  have accepted : (verified.read (read refs.accepted)).toBool = true :=
    checked.trans (decide_eq_true valid)
  have result := verify_result (model := model) refs left separated divisionCandidate
    resultAccepted one zero
  change ((packStep (model := model) refs verified).1.read (read refs.output)) =
    (if 1 < candidate ∧ candidate < modulus ∧ modulus % candidate = 0 then
      .optionSome (CShape.wordOfNat width candidate) else .optionNone) at result
  change (Circuit.ifBitStoreRecord (read refs.accepted) (packVerified (model := model) refs)
    (rightCandidate refs) (packStep refs) (rightStep refs) verified).1.read (read refs.output) = _
  rw [Circuit.ifBitStoreRecord_store, accepted, ite_eq_left rfl]
  exact result.trans (ite_eq_left valid)

/-- The actual left and right checks use the same stored modulus and real comparison operands. -/
structure SelectionFrame {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) : Prop where
  adjacentModulus : refs.adjacent.key ∉ refs.modulus.storageKeys
  candidateModulus : refs.candidate.key ∉ refs.modulus.storageKeys
  adjacentOne : refs.adjacent.key ∉ (read refs.one).storageKeys
  candidateOne : refs.candidate.key ∉ (read refs.one).storageKeys
  adjacentZero : refs.adjacent.key ∉ (read refs.zero).storageKeys
  candidateZero : refs.candidate.key ∉ (read refs.zero).storageKeys
  lowerModulus : refs.accepted.key ∉ refs.modulus.storageKeys
  upperModulus : refs.upper.key ∉ refs.modulus.storageKeys
  divisionModulus : refs.division.key ∉ refs.modulus.storageKeys
  lowerOne : refs.accepted.key ∉ (read refs.one).storageKeys
  upperOne : refs.upper.key ∉ (read refs.one).storageKeys
  divisionOne : refs.division.key ∉ (read refs.one).storageKeys
  divisionZero : refs.division.key ∉ (read refs.zero).storageKeys

/-- Any present result of the real selector equals one of the two declared exact factors. -/
lemma select_sound {N : Nat} (refs : Refs ctx width) (store : Store ctx)
    (separated : PaidVerification.Separation (verification refs))
    (frame : SelectionFrame refs)
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys)
    (one : (store.read (read refs.one)).toNat = 1)
    (zero : (store.read (read refs.zero)).toNat = 0)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (fits : N ≤ 2 ^ width)
    (modulus : (store.read refs.modulus).toNat = N) (factor : Fin (2 ^ width))
    (output : ((selectStep (model := model) refs store).1.read (read refs.output)) =
      .optionSome (.unsignedWord factor)) :
    factor.val = declared.leftFactor ∨ factor.val = declared.rightFactor := by
  let left := (adjacentGCDStep (model := model) refs false store).1
  let verified := (PaidVerification.step (model := model) (verification refs) left).1
  let right := (adjacentGCDStep (model := model) refs true verified).1
  have leftOne : (left.read (read refs.one)).toNat = 1 :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false store
      (read refs.one) frame.adjacentOne frame.candidateOne)).trans one
  have leftZero : (left.read (read refs.zero)).toNat = 0 :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false store
      (read refs.zero) frame.adjacentZero frame.candidateZero)).trans zero
  have leftModulus : (left.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs false store
      refs.modulus frame.adjacentModulus frame.candidateModulus)).trans modulus
  change (Circuit.ifBitStoreRecord (read refs.accepted) (packVerified (model := model) refs)
    (rightCandidate refs) (packStep refs) (rightStep refs) verified).1.read (read refs.output) =
    .optionSome (.unsignedWord factor) at output
  rw [Circuit.ifBitStoreRecord_store] at output
  split at output
  · exact verify_sound (model := model) refs left separated divisionCandidate resultAccepted
      leftOne leftZero declared fits leftModulus factor output
  · have checkOne : (verified.read (read refs.one)).toNat = 1 :=
      (congrArg CShape.Value.toNat (PaidVerification.preserves (model := model)
        (verification refs) left (read refs.one) frame.lowerOne frame.upperOne
        frame.divisionOne)).trans leftOne
    have checkZero : (verified.read (read refs.zero)).toNat = 0 :=
      (congrArg CShape.Value.toNat (PaidVerification.preserves (model := model)
        (verification refs) left (read refs.zero) separated.lowerZero separated.upperZero
        frame.divisionZero)).trans leftZero
    have checkModulus : (verified.read refs.modulus).toNat = N :=
      (congrArg CShape.Value.toNat (PaidVerification.preserves (model := model)
        (verification refs) left refs.modulus frame.lowerModulus frame.upperModulus
        frame.divisionModulus)).trans leftModulus
    have rightOne : (right.read (read refs.one)).toNat = 1 :=
      (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs true verified
        (read refs.one) frame.adjacentOne frame.candidateOne)).trans checkOne
    have rightZero : (right.read (read refs.zero)).toNat = 0 :=
      (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs true verified
        (read refs.zero) frame.adjacentZero frame.candidateZero)).trans checkZero
    have rightModulus : (right.read refs.modulus).toNat = N :=
      (congrArg CShape.Value.toNat (adjacentGCD_read_other (model := model) refs true verified
        refs.modulus frame.adjacentModulus frame.candidateModulus)).trans checkModulus
    exact verify_sound (model := model) refs right separated divisionCandidate resultAccepted
      rightOne rightZero declared fits rightModulus factor output

/-- The left GCD of the actual reduced half power is nontrivial for each counted good unit. -/
lemma good_left_residue {N : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (odd : ¬ Even N) (unit : (ZMod N)ˣ) (good : unit ∈ declared.goodEventUnits) :
    let base := Probability.sampledBase unit
    let halfPower := base ^ (orderOf unit / 2) % N
    let candidate := Nat.gcd (halfPower - 1) N
    1 < candidate ∧ candidate < N ∧ N % candidate = 0 := by
  let sample := NumberTheory.Factoring.RandomBaseUnitSample.ofUnit (model := declared) unit
  let base := Probability.sampledBase unit
  let value := base ^ (orderOf unit / 2)
  let residue := value % N
  obtain ⟨leftLarge, rightLarge⟩ := declared.factors_gt_two_of_not_even odd
  have valid : NumberTheory.Factoring.RandomBaseUnitSample.GoodEvent sample := by
    simpa [NumberTheory.Factoring.SemiprimeFactorModel.goodEventUnits] using good
  have intrinsic : NumberTheory.Factoring.HalfOrderGcdInput N base (orderOf unit) := by
    simpa [sample, base, Probability.sampledBase,
      NumberTheory.Factoring.RandomBaseUnitSample.baseResidue] using
      sample.halfOrderGcdInput_of_goodBase rfl leftLarge rightLarge valid
  have even := Nat.even_iff.mp intrinsic.even_order
  have exponent : orderOf unit / 2 * 2 = orderOf unit := by omega
  have square : value * value ≡ 1 [MOD N] := by
    rw [← pow_two]
    change (base ^ (orderOf unit / 2)) ^ 2 ≡ 1 [MOD N]
    rw [← pow_mul, exponent]
    exact intrinsic.return_to_one
  have positive : 0 < residue := by
    by_contra notPositive
    have residueZero : value % N = 0 := Nat.eq_zero_of_not_pos notPositive
    change (value * value) % N = 1 % N at square
    rw [Nat.mul_mod, residueZero, zero_mul, Nat.zero_mod,
      Nat.mod_eq_of_lt intrinsic.modulus_gt_one] at square
    omega
  have decomposed : value - 1 = N * (value / N) + (residue - 1) := by
    rw [← Nat.add_sub_assoc (Nat.succ_le_of_lt positive), Nat.add_comm]
    exact congrArg (fun nonnegative : Nat => nonnegative - 1) (Nat.mod_add_div value N).symm
  have same : Nat.gcd (value - 1) N = Nat.gcd (residue - 1) N := by
    rw [decomposed, Nat.gcd_mul_left_add_left]
  obtain ⟨lower, upper⟩ := (NumberTheory.Factoring.gcd_bridge_of_half_order intrinsic).1
  change 1 < Nat.gcd (value - 1) N at lower
  change Nat.gcd (value - 1) N < N at upper
  rw [same] at lower upper
  exact ⟨lower, upper, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
