/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Layout
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Packing
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.ParameterReadout

/-!
# The actual residue decision writes the original RSA parameter

The established source choice is consumed by the real initialized decision
program. Every accepted nonunit retains its computed GCD as an early factor;
total rejection produces the original default unit and empty factor. The
local modulus and zero-result facts are supplied by the actual enclosing
allocation and scan, rather than requested from the algorithm caller.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Decision

open Execution
open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N width : Nat}

/-- Every component of the native decision agrees with the original sample at public capacity. -/
lemma samplerDecision_capacity_components (input : Input N) (fits : N ≤ 2 ^ width)
    (value : Fin (2 ^ residueSamplingBits N))
    (output : CWriteRef (Layout.context ctx width) (ParameterShape width))
    (store : Store (Layout.context ctx width))
    (sourceChoice : Proposal.selection (Layout.shared ctx width) store =
      RSA.firstValidResidue (RSA.classifyResidueProposals N
        (RSA.decodeFixedWidthWords (modulusBits N) residueProposalCount value)))
    (modulusValue : (store.read
      (FirstAccepted.cellRead (Layout.modulusCell ctx width))).toNat = N)
    (resultZero : (store.read
      (FirstAccepted.cellRead (Layout.gcdResultCell ctx width))).toNat = 0) :
    let actual := (step (model := model) (Layout.shared ctx width) (Layout.scratch ctx width)
      (Layout.gcdResultCell ctx width) output store).1.read (FirstAccepted.cellRead output)
    let source := parameterValue input value
    actual.first.toNat = source.first.toNat ∧
      actual.second.first.toBool = source.second.first.toBool ∧
      actual.second.second.toNat = source.second.second.toNat := by
  dsimp only
  let shared := Layout.shared ctx width
  let scratch := Layout.scratch ctx width
  let gcdResult := Layout.gcdResultCell ctx width
  let initialized := initializationStore shared scratch store
  let candidate := (store.read (FirstAccepted.cellRead shared.selector.selected)).toNat
  have separated := Layout.samplerLayout_accepted_separated ctx width
  have initializedFields := Layout.samplerLayout_initialized_fields store
  have initializedInputs := Layout.samplerLayout_initialization_inputs store
  have candidateRead : initialized.read (FirstAccepted.cellRead scratch.candidate) =
      store.read (FirstAccepted.cellRead shared.selector.selected) := initializedFields.1
  have unitRead : initialized.read (FirstAccepted.cellRead shared.selector.selected) =
      CShape.wordOfNat width 1 := initializedFields.2.1
  have flagRead : initialized.read (FirstAccepted.cellRead scratch.eligible) = .bit false :=
    initializedFields.2.2
  have acceptedRead : (initialized.read (FirstAccepted.cellRead shared.selector.accepted)).toBool =
      (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool :=
    congrArg CShape.Value.toBool initializedInputs.1
  have modulusRead : (initialized.read shared.modulus).toNat = N :=
    (congrArg CShape.Value.toNat initializedInputs.2.1).trans modulusValue
  have zeroRead : (initialized.read (FirstAccepted.cellRead gcdResult)).toNat = 0 :=
    (congrArg CShape.Value.toNat initializedInputs.2.2).trans resultZero
  have oneFits : 1 < CShape.wordModulus width :=
    input.modulus_gt_one.trans_le fits
  have oneValue : (CShape.wordOfNat width 1).toNat = 1 := by
    simp only [CShape.wordOfNat_val, Nat.mod_eq_of_lt oneFits]
  have zeroValue : (CShape.wordOfNat width 0).toNat = 0 := by
    simp only [CShape.wordOfNat_val, Nat.zero_mod]
  have observed :
      (if (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool then
        some candidate else none) =
      RSA.firstValidResidue (RSA.classifyResidueProposals N
        (RSA.decodeFixedWidthWords (modulusBits N) residueProposalCount value)) := sourceChoice
  rw [decision_read, decisionAcceptance_store, acceptedRead]
  cases accepted : (store.read (FirstAccepted.cellRead shared.selector.accepted)).toBool with
  | false =>
      have rejectedSource : RSA.firstValidResidue (RSA.classifyResidueProposals N
          (RSA.decodeFixedWidthWords (modulusBits N) residueProposalCount value)) = none := by
        exact observed.symm.trans
          (ite_eq_right (fun positive => Bool.false_ne_true (accepted.symm.trans positive)))
      have prepared : RSA.prepareResidueFromBits N (modulusBits N) residueProposalCount value =
          RSA.prepareResidue N none := by
        change RSA.prepareResidue N _ = _
        exact congrArg (RSA.prepareResidue N) rejectedSource
      have expected := sampler_parameterValue_of_none input value prepared
      rw [ite_eq_right Bool.false_ne_true,
        decisionRejected_fields shared scratch separated.candidateUnit
          separated.candidateFlag initialized, unitRead, flagRead]
      exact ⟨oneValue.trans expected.1.symm, expected.2.1.symm,
        zeroValue.trans expected.2.2.symm⟩
  | true =>
      have selectedSource : RSA.firstValidResidue (RSA.classifyResidueProposals N
          (RSA.decodeFixedWidthWords (modulusBits N) residueProposalCount value)) =
            some candidate := by
        exact observed.symm.trans (ite_eq_left accepted)
      have prepared : RSA.prepareResidueFromBits N (modulusBits N) residueProposalCount value =
          RSA.prepareResidue N (some candidate) := by
        change RSA.prepareResidue N _ = _
        exact congrArg (RSA.prepareResidue N) selectedSource
      obtain ⟨_, _, eligible⟩ :=
        RSA.exists_eligible_of_firstValidResidue_classify_eq_some selectedSource
      have positive : 0 < candidate := eligible.1
      have below : candidate < N := eligible.2
      rw [ite_eq_left rfl,
        decisionAccepted_fields (model := model) shared scratch gcdResult
          separated initialized zeroRead]
      rw [candidateRead, unitRead, flagRead, modulusRead, oneValue]
      let agrees (actual : (ParameterShape width).Value) :=
        actual.first.toNat = (parameterValue input value).first.toNat ∧
        actual.second.first.toBool = (parameterValue input value).second.first.toBool ∧
        actual.second.second.toNat = (parameterValue input value).second.second.toNat
      let unitResult : (ParameterShape width).Value :=
        .product (store.read (FirstAccepted.cellRead shared.selector.selected))
          (.product (.bit false) (CShape.wordOfNat width 0))
      let factorResult : (ParameterShape width).Value :=
        .product (CShape.wordOfNat width 1)
          (.product (.bit true) (CShape.wordOfNat width (candidate.gcd N)))
      change agrees (if candidate.gcd N = 1 then unitResult else factorResult)
      by_cases coprime : Nat.Coprime candidate N
      · have chosen : (if candidate.gcd N = 1 then unitResult else factorResult) = unitResult :=
          ite_eq_left (show candidate.gcd N = 1 from coprime)
        have expected := sampler_parameterValue_of_coprime input value prepared below coprime
        exact (congrArg agrees chosen).mpr
          ⟨expected.1.symm, expected.2.1.symm, zeroValue.trans expected.2.2.symm⟩
      · have chosen : (if candidate.gcd N = 1 then unitResult else factorResult) = factorResult :=
          ite_eq_right (show candidate.gcd N ≠ 1 from coprime)
        have expected := sampler_parameterValue_of_not_coprime input value prepared
          positive below coprime
        have candidateFits : candidate < CShape.wordModulus width :=
          CShape.Value.toNat_lt (store.read (FirstAccepted.cellRead shared.selector.selected))
        have gcdFits : Nat.gcd candidate N < CShape.wordModulus width :=
          (Nat.gcd_le_left N positive).trans_lt candidateFits
        have gcdValue : (CShape.wordOfNat width (Nat.gcd candidate N)).toNat =
            Nat.gcd candidate N := by
          simp only [CShape.wordOfNat_val, Nat.mod_eq_of_lt gcdFits]
        exact (congrArg agrees chosen).mpr
          ⟨oneValue.trans expected.1.symm, expected.2.1.symm, gcdValue.trans expected.2.2.symm⟩

/-- The native decision writes the source's complete parameter for the actual scan choice. -/
lemma samplerDecision_source (input : Input N)
    (value : Fin (2 ^ residueSamplingBits N))
    (output : CWriteRef (Layout.context ctx (modulusBits N)) (ParameterShape (modulusBits N)))
    (store : Store (Layout.context ctx (modulusBits N)))
    (sourceChoice : Proposal.selection (Layout.shared ctx (modulusBits N)) store =
      RSA.firstValidResidue (RSA.classifyResidueProposals N
        (RSA.decodeFixedWidthWords (modulusBits N) residueProposalCount value)))
    (modulusValue : (store.read
      (FirstAccepted.cellRead (Layout.modulusCell ctx (modulusBits N)))).toNat = N)
    (resultZero : (store.read
      (FirstAccepted.cellRead (Layout.gcdResultCell ctx (modulusBits N)))).toNat = 0) :
    (step (model := model) (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
      (Layout.gcdResultCell ctx (modulusBits N)) output store).1.read
        (FirstAccepted.cellRead output) = parameterValue input value := by
  have actual := samplerDecision_capacity_components input input.register_fits value output
    store sourceChoice modulusValue resultZero
  let result := (step (model := model) (Layout.shared ctx (modulusBits N))
    (Layout.scratch ctx (modulusBits N)) (Layout.gcdResultCell ctx (modulusBits N)) output
      store).1.read (FirstAccepted.cellRead output)
  change result = _
  have same := sampler_parameterValue_eq_of_components input value
    result.first result.second.first result.second.second actual.1 actual.2.1 actual.2.2
  have rebuild (parameter : (ParameterShape (modulusBits N)).Value) :
      parameter =
        .product parameter.first (.product parameter.second.first parameter.second.second) := by
    cases parameter with
    | product base fields =>
        cases fields
        rfl
  exact (rebuild result).trans same

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Decision
