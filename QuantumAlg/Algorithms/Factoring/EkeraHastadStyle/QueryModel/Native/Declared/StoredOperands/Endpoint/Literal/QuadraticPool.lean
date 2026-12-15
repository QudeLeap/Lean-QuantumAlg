/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Program.Guarded
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Prefix.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Check.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Selection.Candidate.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Selection.Pair
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Workspace.Reset
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Prefix.Layout
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sqrt.Initialize.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sqrt.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sqrt.Layout
import all QuantumAlg.Components.Classical.NumberTheory.Nat.ModCheck.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sub.Resources
import all QuantumAlg.Components.Classical.NumberTheory.IntegerSqrt.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Literal events of the actual bounded quadratic candidate path -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.NumberTheory

noncomputable section

variable (oracles : OracleModel)

private def literalNatSub (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.singleton (model := execution) (.classicalOperation (.wordBinary .lessThan width)) +
    (ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordBinary .bitXor width)) +
      ResourcePool.singleton (model := execution) (.classicalOperation (.wordBinary .sub width)))

private lemma natSub_eq (width : Nat) :
    NatSub.eventEnvelope (model := recoveryLiteralModel oracles) width =
      literalNatSub oracles width := by
  unfold NatSub.eventEnvelope literalNatSub
  rw [poolMax_eq_add_of_disjoint]
  · rfl
  · intro event
    let clear : Resource.Event (recoveryLiteralModel oracles) :=
      .classicalOperation (.wordBinary .bitXor width)
    let subtract : Resource.Event (recoveryLiteralModel oracles) :=
      .classicalOperation (.wordBinary .sub width)
    change ResourcePool.count event (ResourcePool.singleton clear) = 0 ∨
      ResourcePool.count event (ResourcePool.singleton subtract) = 0
    by_cases equal : clear = event
    · right
      subst event
      apply ResourcePool.count_singleton_of_ne
      intro different
      change (Resource.Event.classicalOperation (.wordBinary .bitXor width) :
        Resource.Event (recoveryLiteralModel oracles)) =
          .classicalOperation (.wordBinary .sub width) at different
      have labels := Resource.Event.classicalOperation.inj different
      cases labels
    · left
      exact ResourcePool.count_singleton_of_ne (Ne.symm equal) 1

private def literalNatSqrt (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let doubled := width + width
  let bitXor := ResourcePool.singleton (model := execution)
    (.classicalOperation (.wordBinary .bitXor width))
  let initial := ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordResize width doubled)) +
    (bitXor + (bitXor + (ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordUnary .increment width)) +
      ResourcePool.scale (width - 1) (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordUnary .shiftLeft width))))))
  let step := ResourcePool.ofList (model := execution)
    [.classicalOperation (.addCarry width),
      .classicalOperation (.mulFull width width),
      .classicalOperation (.wordBinary .lessThan doubled),
      .classicalOperation (.bit .not),
      .classicalOperation (.wordUnary .copy width),
      .classicalOperation (.wordUnary .shiftRight width)]
  initial + (ResourcePool.scale width step +
    ResourcePool.singleton (model := execution) (.classicalOperation (.wordUnary .copy width)))

private lemma natSqrt_eq (width : Nat) :
    NatSqrt.eventEnvelope (model := recoveryLiteralModel oracles) width =
      literalNatSqrt oracles width := rfl

private def literalQuadraticCandidate (short : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let center := short + 1
  let modulus := center + center
  let factor := center + 1
  let prepared := ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordResize short center),
      .classicalOperation (.wordUnary .increment center),
      .classicalOperation (.mulFull center center)] + literalNatSub oracles modulus
  let suffix := ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordResize center factor),
      .classicalOperation (.wordResize modulus factor)] + literalNatSub oracles factor +
    ResourcePool.singleton (model := execution) (.classicalOperation (.addCarry factor))
  (prepared + literalNatSqrt oracles modulus) + suffix

private lemma quadraticCandidate_eq (short : Nat) :
    QuadraticCandidates.eventEnvelope (model := recoveryLiteralModel oracles) short =
      literalQuadraticCandidate oracles short := by
  unfold QuadraticCandidates.eventEnvelope QuadraticPrefix.eventEnvelope
    QuadraticPrefix.discriminantEnvelope QuadraticCandidates.suffixEnvelope
    literalQuadraticCandidate
  rw [natSub_eq, natSub_eq, natSqrt_eq]
  rfl

private def literalQuadraticCheck (short : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let center := short + 1
  let modulus := center + center
  let factor := center + 1
  let positive := ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordResize factor modulus)) +
    (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordBinary .lessThan modulus)) +
      ((ResourcePool.singleton (model := execution) (.classicalOperation (.divRem modulus factor)) +
          ResourcePool.singleton (model := execution)
            (.classicalOperation (.wordBinary .equal factor))) +
        ResourcePool.singleton (model := execution) (.classicalOperation (.bit .and))))
  let check := ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordBinary .lessThan factor)) +
    (positive + ResourcePool.singleton (model := execution) (.classicalOperation (.bit .xor)))
  let select := ResourcePool.ofList (model := execution)
      [.classicalOperation (.bit .not), .classicalOperation (.bit .and)] +
    ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordUnary .copy factor), .classicalOperation (.bit .copy)]
  check + select

private lemma quadraticCheck_eq (short : Nat) :
    QuadraticCandidateSelect.eventEnvelope (model := recoveryLiteralModel oracles) short =
      literalQuadraticCheck oracles short := by
  unfold QuadraticCandidateSelect.eventEnvelope QuadraticCandidateCheck.eventEnvelope
    literalQuadraticCheck
  rw [poolMax_eq_add_of_disjoint]
  · rfl
  · intro event
    let xor : Resource.Event (recoveryLiteralModel oracles) := .classicalOperation (.bit .xor)
    change _ ∨ ResourcePool.count event (ResourcePool.singleton xor) = 0
    by_cases equal : xor = event
    · left
      subst event
      simp only [QuadraticCandidateCheck.positiveEventEnvelope, NatModCheck.eventEnvelope,
        ResourcePool.count_add, Nat.add_eq_zero_iff]
      repeat' apply And.intro
      all_goals
        exact count_classical_singleton_of_ne oracles (by intro labels; cases labels)
    · right
      exact ResourcePool.count_singleton_of_ne (Ne.symm equal) 1

/-- Keep both actual conditional budgets, the same square-root cap and both checked outputs. -/
lemma quadraticGuarded_eq_literal (short : Nat) :
    let execution := recoveryLiteralModel oracles
    let center := short + 1
    let width := center + center
    let reset := ResourcePool.ofList (model := execution)
      [.classicalOperation (.wordBinary .bitXor (width + width)),
        .classicalOperation (.wordBinary .bitXor width),
        .classicalOperation (.wordBinary .bitXor width),
        .classicalOperation (.wordBinary .bitXor width)]
    let check := literalQuadraticCheck oracles short
    QuadraticRecoveryGuarded.eventEnvelope (model := execution) short =
      reset + (literalQuadraticCandidate oracles short + (check + check)) := by
  dsimp only
  unfold QuadraticRecoveryGuarded.eventEnvelope QuadraticRecoveryMachine.eventEnvelope
    QuadraticCandidatePairSelect.eventEnvelope
  rw [quadraticCandidate_eq, quadraticCheck_eq, poolMax_zero]
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
