/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Fourier
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.KernelAction

/-!
# Physical chronological readout weights of the runtime member

The complete actual recorded outcomes with each fixed pair of measured
bit tuples have the original joint Born weight. The arithmetic labels are
summed over their actual records, including the paid inverse and its return.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators

private lemma weighted_fiber {Outcome Readout : Type} [Fintype Outcome] [DecidableEq Readout]
    (tag : Outcome → Readout) (weight observed : Outcome → ℝ) (ideal : Readout → ℝ)
    (wanted : Readout) (branch : ∀ outcome, observed outcome = weight outcome * ideal (tag outcome))
    (normalized : (∑ outcome, if tag outcome = wanted then weight outcome else 0) = 1) :
    (∑ outcome, if tag outcome = wanted then observed outcome else 0) = ideal wanted := by
  calc
    _ = ∑ outcome, (if tag outcome = wanted then weight outcome else 0) * ideal wanted := by
      apply Finset.sum_congr rfl
      intro outcome _
      by_cases hit : tag outcome = wanted
      · rw [ite_eq_left hit, ite_eq_left hit]
        exact (branch outcome).trans (congrArg (fun r => weight outcome * ideal r) hit)
      · rw [ite_eq_right hit, ite_eq_right hit, zero_mul]
    _ = ideal wanted := by rw [← Finset.sum_mul, normalized, one_mul]

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Outer := Ctx caller noQuantum m ell (width + 1)

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  (before : Store (Outer caller noQuantum m ell width) × model.HiddenState)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]

private abbrev Outcomes :=
  actual caller noQuantum m ell (width + 1) generator target modulus environment

variable (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
  (unit : (ZMod sourceModulus.toNat)ˣ)
  (modulusValue :
    (before.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat =
      sourceModulus.toNat)
  (baseValue :
    (before.1.read (Stream.input caller noQuantum m ell (width + 1) generator)).toNat =
      (unit : ZMod sourceModulus.toNat).val)
  (coprime : Nat.Coprime
    (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat
    sourceModulus.toNat)

private def placedSeed (Reference : Register) (reference : Reference.Index) :
    HilbertVector ((Outer caller noQuantum m ell width).register.prod Reference) :=
  EncodedPower.wordKet (Outer caller noQuantum m ell width) (width + 1)
    (context_wires caller noQuantum m ell (width + 1)) Reference 0
    (Stream.canonicalWord (width + 1) sourceModulus.toNat fitted
      (Stream.unitSource sourceModulus.toNat positive 1)) reference

private def observedWord (Reference : Register) (reference : Reference.Index)
    (outcome : (Outcomes caller noQuantum m ell width generator target modulus environment).1) :
    HilbertVector ((Outer caller noQuantum m ell width).register.prod Reference) :=
  let chosen := Outcomes caller noQuantum m ell width generator target modulus environment
  letI : Fintype chosen.1 := chosen.2.1
  (referenceLift Reference (chosen.2.2.operator before outcome)).applyVec
    (placedSeed caller noQuantum m ell width sourceModulus positive fitted Reference reference)

include modulusValue baseValue in
private lemma observed_word_weight (Reference : Register) (reference : Reference.Index)
    (outcome : (Outcomes caller noQuantum m ell width generator target modulus environment).1) :
    let tags := jointTags caller noQuantum m ell (width + 1) generator target modulus environment
      outcome
    ‖observedWord caller noQuantum m ell width generator target modulus environment before
        sourceModulus positive fitted Reference reference outcome‖ ^ 2 =
      jointWeight caller noQuantum m ell width generator target modulus environment before
          outcome *
        memberFourierWeight m ell wordWidth sourceModulus unit
          (ModularMultiplication.unitOfCoprime coprime) (measuredMemberFrequencies m ell tags).1
          (measuredMemberFrequencies m ell tags).2 := by
  dsimp only [observedWord, placedSeed]
  rw [joint_scalar_action caller noQuantum m ell width generator target modulus environment
      before sourceModulus.toNat positive fitted unit modulusValue baseValue coprime outcome
      Reference (Stream.unitSource sourceModulus.toNat positive 1) reference,
    norm_smul, mul_pow, sourceExpansion_norm_sq, ← joint_weight_norm,
    jointTaggedKernel_seed_weight]

include modulusValue baseValue in
/-- All actual records at the fixed readout have the original joint Born weight. -/
lemma actual_canonical_fiber_weight (Reference : Register) (reference : Reference.Index)
    (wanted : MemberReadouts m ell) :
    let chosen := Outcomes caller noQuantum m ell width generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    (∑ outcome : chosen.1,
      if jointTags caller noQuantum m ell (width + 1) generator target modulus environment
          outcome = wanted then
        ‖observedWord caller noQuantum m ell width generator target modulus environment before
          sourceModulus positive fitted Reference reference outcome‖ ^ 2 else 0) =
      memberFourierWeight m ell wordWidth sourceModulus unit
        (ModularMultiplication.unitOfCoprime coprime) (measuredMemberFrequencies m ell wanted).1
        (measuredMemberFrequencies m ell wanted).2 := by
  let chosen := Outcomes caller noQuantum m ell width generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let tag : chosen.1 → MemberReadouts m ell :=
    jointTags caller noQuantum m ell (width + 1) generator target modulus environment
  let weight : chosen.1 → ℝ :=
    jointWeight caller noQuantum m ell width generator target modulus environment before
  let observed : chosen.1 → ℝ := fun outcome =>
    ‖observedWord caller noQuantum m ell width generator target modulus environment before
      sourceModulus positive fitted Reference reference outcome‖ ^ 2
  let ideal : MemberReadouts m ell → ℝ := fun tags =>
    memberFourierWeight m ell wordWidth sourceModulus unit
      (ModularMultiplication.unitOfCoprime coprime) (measuredMemberFrequencies m ell tags).1
      (measuredMemberFrequencies m ell tags).2
  have branch : ∀ outcome : chosen.1, observed outcome = weight outcome * ideal (tag outcome) := by
    intro outcome
    exact observed_word_weight caller noQuantum m ell width generator target modulus environment
      before sourceModulus positive fitted unit modulusValue baseValue coprime Reference
      reference outcome
  have normalized :
      (∑ outcome : chosen.1, if tag outcome = wanted then weight outcome else 0) = 1 := by
    exact joint_fiber_weight caller noQuantum m ell width generator target modulus environment
      before sourceModulus.toNat positive fitted unit modulusValue baseValue coprime wanted
  exact weighted_fiber tag weight observed ideal wanted branch normalized

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
