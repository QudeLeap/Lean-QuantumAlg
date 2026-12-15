/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Step
import all QuantumAlg.Util.Classical.NumberTheory.Euclidean

/-! # Literal native coordinates of the stored RSA opening, setup and final selection -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ClassicalRoutines.Modular
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

/-- One native operation label in the actual RSA execution model. -/
def literalClassicalEvent (label : Resource.ClassicalOpLabel) : Resource.Event Model :=
  .classicalOperation label

/-- The two proposal decode operations and the original eligible selector. -/
def literalSourceProposal (q w : Nat) : ResourcePool Model :=
  let execution := Model
  let decoder : ResourcePool Model := ResourcePool.scale q
      (ResourcePool.singleton (model := execution)
        (literalClassicalEvent (.wordUnary .shiftLeft q)) +
        ResourcePool.singleton (model := execution)
          (literalClassicalEvent (.wordUnary .increment q)))
  let comparison : ResourcePool Model := ResourcePool.ofList (model := execution)
      [literalClassicalEvent (.wordResize q w), literalClassicalEvent (.wordBinary .lessThan w),
        literalClassicalEvent (.wordBinary .lessThan w), literalClassicalEvent (.bit .and)]
  let selector : ResourcePool Model := ResourcePool.ofList (model := execution)
      [literalClassicalEvent (.bit .not), literalClassicalEvent (.bit .and)] +
      ResourcePool.ofList (model := execution)
        [literalClassicalEvent (.wordUnary .copy q), literalClassicalEvent (.bit .copy)]
  (decoder + comparison) + selector

private def literalDecisionInitialization (q : Nat) : ResourcePool Model :=
  ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordUnary .copy q), literalClassicalEvent (.wordBinary .bitXor q),
      literalClassicalEvent (.wordUnary .increment q), literalClassicalEvent (.bit .xor)]

private def literalGcd (w : Nat) : ResourcePool Model :=
  let initial : ResourcePool Model := ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordUnary .copy w), literalClassicalEvent (.wordUnary .copy w),
      literalClassicalEvent (.wordBinary .equal w), literalClassicalEvent (.bit .not)]
  let step : ResourcePool Model := ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.divRem w w), literalClassicalEvent (.wordUnary .copy w),
      literalClassicalEvent (.wordUnary .copy w), literalClassicalEvent (.wordBinary .equal w),
      literalClassicalEvent (.bit .not)]
  initial + (ResourcePool.scale (2 * w + 1) step +
    ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordUnary .copy w)))

private def literalDecisionResult (q w : Nat) : ResourcePool Model :=
  ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordUnary .copy q), literalClassicalEvent (.wordBinary .bitXor q)] +
    ResourcePool.ofList (model := Model)
      [literalClassicalEvent (.wordResize w q), literalClassicalEvent (.bit .not)]

private def literalDecisionAccepted (q w : Nat) : ResourcePool Model :=
  let comparison : ResourcePool Model := ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordResize q w), literalClassicalEvent (.wordBinary .equal w)]
  ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordResize q w)) +
    (literalGcd w + (comparison + literalDecisionResult q w))

/-- The original unit decision, including the complete paid Euclidean word. -/
def literalSourceDecision (q w : Nat) : ResourcePool Model :=
  literalDecisionInitialization q + (literalDecisionAccepted q w +
    ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.nominalEncoding (.packProduct q (1 + q)))))

private lemma proposal_eq (q : Nat) :
    ShorStyle.Canonical.Sampler.Proposal.slotEnvelope Model q =
      literalSourceProposal q (q + 1) := rfl

private lemma gcd_eq (w : Nat) :
    ClassicalRoutines.NumberTheory.GCD.nativeEnvelope Model w = literalGcd w := by
  unfold ClassicalRoutines.NumberTheory.GCD.nativeEnvelope literalGcd
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel
  rfl

private lemma accepted_decision_eq (q : Nat) :
    ShorStyle.Canonical.Sampler.Decision.acceptedEnvelope Model q =
      literalDecisionAccepted q (q + 1) := by
  unfold ShorStyle.Canonical.Sampler.Decision.acceptedEnvelope literalDecisionAccepted
  rw [gcd_eq]
  rfl

private lemma decision_eq (q : Nat) :
    ShorStyle.Canonical.Sampler.Decision.nativeEnvelope Model q =
      literalSourceDecision q (q + 1) := by
  unfold ShorStyle.Canonical.Sampler.Decision.nativeEnvelope literalSourceDecision
  rw [accepted_decision_eq]
  rfl

/-- One paid proposal draw uses the original Shor source plus the actual borrowed-word resize. -/
def literalDrawEnvelope (q width : Nat) : ResourcePool Model :=
  ResourcePool.singleton (model := Model) (literalClassicalEvent (.randomBits (16 * q))) +
    ((ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.wordResize (width + 1) (q + 1))) +
      ResourcePool.scale 16 (literalSourceProposal q (q + 1))) +
      literalSourceDecision q (q + 1))

lemma drawEnvelope_eq_literal (N : Nat) :
    Source.drawEnvelope N = literalDrawEnvelope (Nat.clog 2 N) (Nat.clog 2 (N + 1)) := by
  rw [Source.drawEnvelope, ShorStyle.Canonical.Sampler.Proposal.scanEnvelope,
    proposal_eq, decision_eq]
  rfl

private def literalMultiply (width : Nat) : ResourcePool Model :=
  ResourcePool.singleton (model := Model) (literalClassicalEvent (.mulFull width width)) +
    ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.divRem (width + width) (width + 1))) +
    ResourcePool.singleton (model := Model) (literalClassicalEvent (.wordResize (width + 1) width))

private def literalRuntimePower (width exponent : Nat) : ResourcePool Model :=
  ResourcePool.singleton (model := Model) (literalClassicalEvent (.residueEncoding .unpack width)) +
    (ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.wordUnary .copy (width + 1))) +
      (ResourcePool.singleton (model := Model)
        (literalClassicalEvent (.wordUnary .increment width)) +
        (ResourcePool.scale exponent (literalMultiply width + literalMultiply width) +
          ResourcePool.singleton (model := Model)
            (literalClassicalEvent (.wordUnary .copy width)))))

/-- The four actual operand-opening instructions followed by the native power allowance. -/
def literalSetupEnvelope (q width : Nat) : ResourcePool Model :=
  ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordResize q width),
      literalClassicalEvent (.residueEncoding .pack width),
      literalClassicalEvent (.wordUnary .decrement (width + 1)),
      literalClassicalEvent (.wordUnary .shiftRight (width + 1))] +
    literalRuntimePower width (width + 1)

lemma setupEnvelope_eq_literal (N : Nat) :
    Trial.setupEnvelope N = literalSetupEnvelope (Nat.clog 2 N) (Nat.clog 2 (N + 1)) := rfl

/-- The seed initializer charges exactly both instructions that read the original word. -/
def literalPreparationClassical (width : Nat) : ResourcePool Model :=
  ResourcePool.ofList (model := Model)
    [literalClassicalEvent (.wordUnary .increment (width + 1)),
      literalClassicalEvent (.wordBinary .equal (width + 1))]

lemma preparationClassicalBudget_eq_literal (N : Nat) :
    preparationClassicalBudget N = literalPreparationClassical (Nat.clog 2 (N + 1)) := rfl

/-- First stored factors are read and copied under the fixed selector and packed once. -/
def literalSelectionClassical (q count : Nat) : ResourcePool Model :=
  ResourcePool.scale count
      (ResourcePool.ofList (model := Model)
        [literalClassicalEvent (.nominalEncoding (.unpackOption q)),
        literalClassicalEvent (.wordUnary .copy q), literalClassicalEvent (.bit .copy)]) +
    ResourcePool.singleton (model := Model)
      (literalClassicalEvent (.nominalEncoding (.packOption q)))

lemma selectionClassicalBudget_eq_literal (N count : Nat) :
    selectionClassicalBudget N count = literalSelectionClassical (Nat.clog 2 N) count := rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
