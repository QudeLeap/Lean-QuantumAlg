/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Control
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Good
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Prefix

/-!
# The actual recovery succeeds on counted odd-semiprime source outcomes

The stored sampler tag, original modulus, and measured phase choose the
actual order decoder. The actual order guard passes on the recovered true
order, and the paid half-power and verifier produce the declared left-first
factor.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def freeRead {kind : ProblemKind} {localCtx : RuntimeCtx kind} {shape : CShape}
    (keys : List StorageKey) (input : CInputRef localCtx shape) : Prop :=
  ∀ key ∈ keys, key ∉ input.storageKeys

private def initialKeys {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) := [refs.zero.key, refs.one.key]

private def prefixKeys {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) :=
  [refs.base.key, refs.order.key, refs.expandedOrder.key]

private def guardKeys {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) :=
  [refs.zeroOrder.key, refs.accepted.key, refs.upper.key]

/-- Original input and numeric comparison operands survive the actual order-control writes. -/
structure OddRouteFrame {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) : Prop where
  oneZero : refs.one.key ∉ (read refs.zero).storageKeys
  initializeModulus : freeRead (initialKeys refs) refs.modulus
  initializeParameter : freeRead (initialKeys refs) refs.parameter
  initializePhase : freeRead (initialKeys refs) refs.phase
  prefixPhase : refs.base.key ∉ refs.phase.storageKeys
  prefixModulus : freeRead (prefixKeys refs) refs.modulus
  prefixOne : freeRead (prefixKeys refs) (read refs.one)
  prefixZero : freeRead (prefixKeys refs) (read refs.zero)
  orderBase : refs.order.key ∉ (read refs.base).storageKeys
  expandedBase : refs.expandedOrder.key ∉ (read refs.base).storageKeys
  guardModulus : freeRead (guardKeys refs) refs.modulus
  guardBase : freeRead (guardKeys refs) (read refs.base)
  guardExpanded : freeRead (guardKeys refs) (read refs.expandedOrder)
  guardOne : freeRead (guardKeys refs) (read refs.one)
  guardZero : freeRead (guardKeys refs) (read refs.zero)

/-- The actual paid recovery returns a declared factor on the given counted good observation. -/
lemma code_good_odd {N : Nat} (refs : Refs ctx width)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (odd : ¬ Even N)
    (bounds : RegisterBounds N width) (unit : (ZMod N)ˣ) (good : unit ∈ declared.goodEventUnits)
    (outcome : Fin (2 * width) → Bool) (store : Store ctx)
    (represented : (store.read refs.modulus).toNat = N)
    (storedBase : (store.read refs.parameter).first.toNat = Probability.sampledBase unit)
    (noEarly : (store.read refs.parameter).second.first.toBool = false)
    (measured : store.read refs.phase = .bits outcome)
    (recoverable : OrderFinding.ShorSourceJoint.NativeRecoverableOutcome unit (orderOf unit)
      outcome)
    (route : OddRouteFrame refs) (guard : OrderCheckSeparated refs)
    (power : PowerFrame refs) (selection : SelectionFrame refs)
    (verified : PaidVerification.Separation (verification refs))
    (halfBase : refs.halfOrder.key ∉ (read refs.base).storageKeys)
    (candidateFree : refs.candidate.key ∉
      (CInputRef.product (read refs.adjacent) refs.modulus).storageKeys)
    (divisionCandidate : refs.division.key ∉ (read refs.candidate).storageKeys)
    (resultAccepted : refs.resultWord.key ∉ (read refs.accepted).storageKeys) :
    ∃ divisor, ((step (model := model) refs store).1.read (read refs.output)) =
      .optionSome (CShape.wordOfNat width divisor) ∧
      (divisor = declared.leftFactor ∨ divisor = declared.rightFactor) := by
  let input := Probability.Input.ofSemiprimeModel declared
  let source := Probability.sampledOrderInput input unit
  let spec : ClassicalAlgorithms.Modular.ModulusSpec width :=
    ⟨N, input.modulus_ge_two, bounds.register_fits⟩
  let orderSpec : ClassicalAlgorithms.OrderRecovery.Spec width (2 * width) := ⟨spec⟩
  let base : ClassicalAlgorithms.Modular.Residue spec :=
    ⟨Probability.sampledBase unit, (Probability.sampledBaseIndex_eligible input unit).2⟩
  let order := ClassicalAlgorithms.OrderRecovery.candidateWord (2 * width) (orderOf unit)
  let initial := initializedStore (model := model) refs store
  let recovered := (orderPrefixStep (model := model) refs initial).1
  let checked := (orderCheckStep (model := model) refs recovered).1
  have initialRead {shape : CShape} (observed : CInputRef ctx shape)
      (free : freeRead (initialKeys refs) observed) : initial.read observed = store.read observed :=
    initialized_read_other (model := model) refs store observed
      (free _ (by simp [initialKeys])) (free _ (by simp [initialKeys]))
  have initialN : (initial.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (initialRead refs.modulus route.initializeModulus)).trans
      represented
  have initialWord : initial.read refs.modulus = .unsignedWord spec.extendedWord := by
    cases stored : initial.read refs.modulus with
    | unsignedWord actual =>
      have decoded : actual.val = N := by simpa only [stored, CShape.Value.toNat] using initialN
      exact congrArg CShape.Value.unsignedWord (Fin.ext decoded)
  have initialParameter := initialRead refs.parameter route.initializeParameter
  have initialBase : (initial.read refs.parameter).first.toNat = Probability.sampledBase unit :=
    (congrArg (fun value => value.first.toNat) initialParameter).trans storedBase
  have initialPhase : initial.read refs.phase = .bits outcome :=
    (initialRead refs.phase route.initializePhase).trans measured
  have baseModulus : refs.base.key ∉ refs.modulus.storageKeys :=
    route.prefixModulus _ (by simp [prefixKeys])
  have canonical : OrderFinding.ShorSourceJoint.NativeRecoverableOutcome
      (ZMod.unitOfCoprime (Probability.sampledBase unit) source.coprime) (orderOf unit) outcome :=
    by simpa only [Probability.unitOfCoprime_sampledBase_eq input unit] using recoverable
  have storedOrder : recovered.read (read refs.expandedOrder) =
      .product (.bit true) (.unsignedWord order) :=
    orderPrefix_trueOrder (model := model) refs bounds source
      (Probability.sampledBaseIndex_eligible input unit).2 initial outcome baseModulus
      route.prefixPhase initialN initialBase initialPhase canonical
  have baseWord : recovered.read (read refs.base) = .canonicalResidue base.toWord :=
    orderPrefix_preserves_base (model := model) refs orderSpec initial base.toWord
      route.orderBase route.expandedBase baseModulus initialWord initialBase
  have prefixRead {shape : CShape} (observed : CInputRef ctx shape)
      (free : freeRead (prefixKeys refs) observed) :
      recovered.read observed = initial.read observed :=
    orderPrefix_read_other (model := model) refs orderSpec initial observed
      (free _ (by simp [prefixKeys])) (free _ (by simp [prefixKeys]))
      (free _ (by simp [prefixKeys])) baseModulus initialWord
  have guardRead {shape : CShape} (observed : CInputRef ctx shape)
      (free : freeRead (guardKeys refs) observed) :
      checked.read observed = recovered.read observed :=
    orderCheck_read_other (model := model) refs recovered observed (free _ (by simp [guardKeys]))
      (free _ (by simp [guardKeys])) (free _ (by simp [guardKeys]))
  have checkedWord : checked.read refs.modulus = .unsignedWord spec.extendedWord :=
    (guardRead refs.modulus route.guardModulus).trans
      ((prefixRead refs.modulus route.prefixModulus).trans initialWord)
  have checkedBase : checked.read (read refs.base) = .canonicalResidue base.toWord :=
    (guardRead (read refs.base) route.guardBase).trans baseWord
  have checkedOrder : checked.read (.second (read refs.expandedOrder)) = .unsignedWord order :=
    congrArg CShape.Value.second
      ((guardRead (read refs.expandedOrder) route.guardExpanded).trans storedOrder)
  have constants := initialized_constants (model := model) refs store route.oneZero
  have checkedOne : (checked.read (read refs.one)).toNat = 1 :=
    (congrArg CShape.Value.toNat ((guardRead (read refs.one) route.guardOne).trans
      (prefixRead (read refs.one) route.prefixOne))).trans constants.1
  have checkedZero : (checked.read (read refs.zero)).toNat = 0 :=
    (congrArg CShape.Value.toNat ((guardRead (read refs.zero) route.guardZero).trans
      (prefixRead (read refs.zero) route.prefixZero))).trans constants.2
  have orderVal : order.val = orderOf unit :=
    ClassicalAlgorithms.OrderRecovery.candidateWord_val_of_lt
      (OrderFinding.ShorSourceJoint.order_fits_candidateWord source
        (CapacityQuery.phase_bound bounds))
  let sample := NumberTheory.Factoring.RandomBaseUnitSample.ofUnit (model := declared) unit
  obtain ⟨leftLarge, rightLarge⟩ := declared.factors_gt_two_of_not_even odd
  have valid : NumberTheory.Factoring.RandomBaseUnitSample.GoodEvent sample := by
    simpa [NumberTheory.Factoring.SemiprimeFactorModel.goodEventUnits] using good
  have intrinsic := sample.halfOrderGcdInput_of_goodBase rfl leftLarge rightLarge valid
  have positive : 0 < order.val := by rw [orderVal]; exact source.order_pos
  have evenOrderValue : Even order.val := by rw [orderVal]; exact intrinsic.even_order
  obtain ⟨written, factor⟩ := halfOrder_good (model := model) refs spec base order checked
    power selection verified halfBase candidateFree divisionCandidate resultAccepted
    checkedOne checkedZero checkedWord checkedBase checkedOrder declared odd unit good rfl rfl
    orderVal
  refine ⟨_, ?_, factor⟩
  have branch := code_odd_order_store (model := model) refs store
    (by change ¬ Even (initial.read refs.modulus).toNat; rwa [initialN])
    ((congrArg (fun value => value.second.first.toBool) initialParameter).trans noEarly)
  rw [branch]
  change (guardStep (model := model) refs recovered).1.read (read refs.output) = _
  rw [guard_from_positive_even (model := model) refs recovered guard order
    storedOrder positive evenOrderValue]
  exact written

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
