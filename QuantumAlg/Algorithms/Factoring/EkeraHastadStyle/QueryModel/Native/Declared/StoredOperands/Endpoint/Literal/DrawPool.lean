/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Paid
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Parameters
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Step
import all QuantumAlg.Util.Classical.NumberTheory.Euclidean

/-! # Literal events of the original retained draw and paid unit decision -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- The two proposal decode operations and the original eligible selector. -/
def literalProposal (N : Nat) (q w : Nat) : ResourcePool (model N) :=
  let execution := model N
  let decoder := ResourcePool.scale q
      (ResourcePool.singleton (model := execution) (.classicalOperation (.wordUnary .shiftLeft q)) +
        ResourcePool.singleton (model := execution) (.classicalOperation (.wordUnary .increment q)))
  let comparison := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordResize q w), .classicalOperation (.wordBinary .lessThan w),
        .classicalOperation (.wordBinary .lessThan w), .classicalOperation (.bit .and)]
  let selector := ResourcePool.ofList (model := execution)
      [.classicalOperation (.bit .not), .classicalOperation (.bit .and)] +
      ResourcePool.ofList (model := execution)
        [.classicalOperation (.wordUnary .copy q), .classicalOperation (.bit .copy)]
  (decoder + comparison) + selector

/-- The original unit decision, including the complete paid Euclidean word. -/
def literalDecision (N : Nat) (q w : Nat) : ResourcePool (model N) :=
  let execution := model N
  let initialization := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordUnary .copy q), .classicalOperation (.wordBinary .bitXor q),
        .classicalOperation (.wordUnary .increment q), .classicalOperation (.bit .xor)]
  let gcdInitialization := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordUnary .copy w), .classicalOperation (.wordUnary .copy w),
        .classicalOperation (.wordBinary .equal w), .classicalOperation (.bit .not)]
  let gcdStep := ResourcePool.ofList (model := execution)
      [.classicalOperation (.divRem w w), .classicalOperation (.wordUnary .copy w),
        .classicalOperation (.wordUnary .copy w), .classicalOperation (.wordBinary .equal w),
        .classicalOperation (.bit .not)]
  let gcd := gcdInitialization +
      (ResourcePool.scale (2 * w + 1) gcdStep +
        ResourcePool.singleton (model := execution) (.classicalOperation (.wordUnary .copy w)))
  let gcdComparison := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordResize q w), .classicalOperation (.wordBinary .equal w)]
  let result := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordUnary .copy q), .classicalOperation (.wordBinary .bitXor q)] +
      ResourcePool.ofList (model := execution)
        [.classicalOperation (.wordResize w q), .classicalOperation (.bit .not)]
  let accepted :=
      ResourcePool.singleton (model := execution) (.classicalOperation (.wordResize q w)) +
        (gcd + (gcdComparison + result))
  let decision := initialization + (accepted +
      ResourcePool.singleton (model := execution)
        (.classicalOperation (.nominalEncoding (.packProduct q (1 + q)))))
  decision

private lemma proposal_eq (N q : Nat) :
    ShorStyle.Canonical.Sampler.Proposal.slotEnvelope (model N) q =
      literalProposal N q (q + 1) := rfl

private lemma decision_eq (N q : Nat) :
    ShorStyle.Canonical.Sampler.Decision.nativeEnvelope (model N) q =
      literalDecision N q (q + 1) := by
  unfold ShorStyle.Canonical.Sampler.Decision.nativeEnvelope
    ShorStyle.Canonical.Sampler.Decision.initializationEvents
    ShorStyle.Canonical.Sampler.Decision.acceptedEnvelope
    ShorStyle.Canonical.Sampler.Decision.comparisonEvents
    ShorStyle.Canonical.Sampler.Decision.resultEnvelope
      ShorStyle.Canonical.Sampler.Decision.unitEvents
    ShorStyle.Canonical.Sampler.Decision.factorEvents literalDecision
    ClassicalRoutines.NumberTheory.GCD.nativeEnvelope
    ClassicalRoutines.NumberTheory.GCD.initializationEvents
    ClassicalRoutines.NumberTheory.GCD.remainderEvents
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel
  rfl

/-- Keep every source draw, proposal comparison, GCD step and selected factor coordinate. -/
lemma drawEventBudget_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let w := q + 1
    let execution := model N
    StoredSource.drawEventBudget (paidOracle N) N =
      ResourcePool.singleton (model := execution) (.classicalOperation (.randomBits (16 * q))) +
        (ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordResize (Nat.clog 2 (N + 1) + 1) w)) +
          (ResourcePool.scale 16 (literalProposal N q w) + literalDecision N q w)) := by
  rw [StoredSource.drawEventBudget, StoredSource.remainingEvents,
    ShorStyle.Canonical.Sampler.Proposal.scanEnvelope, proposal_eq, decision_eq]
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
