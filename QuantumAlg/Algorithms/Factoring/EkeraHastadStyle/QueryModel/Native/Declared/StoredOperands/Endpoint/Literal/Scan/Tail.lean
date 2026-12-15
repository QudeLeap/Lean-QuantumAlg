/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Offset.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Offset.Totals
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Slot.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Exponent.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Selection.Resources
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Exact coordinates of both normalization arms and the complete actual scan -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (oracles : OracleModel)

/-- Native word operations of one complete bounded modular-power slot. -/
def literalPower (width exponentWidth : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let multiply := ResourcePool.singleton (model := execution)
      (.classicalOperation (.mulFull width width)) +
    ResourcePool.singleton (model := execution)
      (.classicalOperation (.divRem (width + width) (width + 1))) +
    ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordResize (width + 1) width))
  ResourcePool.singleton (model := execution)
    (.classicalOperation (.residueEncoding .unpack width)) +
    (ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordUnary .copy (width + 1))) +
      (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordUnary .increment width)) +
        (ResourcePool.scale exponentWidth (multiply + multiply) +
          ResourcePool.singleton (model := execution)
            (.classicalOperation (.wordUnary .copy width)))))

private lemma power_eq (width exponentWidth : Nat) :
    ClassicalRoutines.Modular.NativePower.Runtime.eventEnvelope (recoveryLiteralModel oracles)
      width exponentWidth =
      literalPower oracles width exponentWidth := rfl

private def exponentSign (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  if 0 < width then
    ResourcePool.singleton (model := execution) (.classicalOperation (.bit .copy))
  else ResourcePool.singleton (model := execution) (.classicalOperation (.bit .xor))

private def exponentMagnitude (width : Nat) (negative : Bool) :
    ResourcePool (recoveryLiteralModel oracles) :=
  if negative then
    ResourcePool.ofList (model := recoveryLiteralModel oracles)
      [.classicalOperation (.wordUnary .complement width),
        .classicalOperation (.wordUnary .increment width)]
  else ResourcePool.singleton (model := recoveryLiteralModel oracles)
    (.classicalOperation (.wordUnary .copy width))

private def exponentTail (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList (model := recoveryLiteralModel oracles)
    [.classicalOperation (.wordUnary .copy width),
      .classicalOperation (.wordBinary .equal width),
      .classicalOperation (.bit .not),
      .classicalOperation (.wordBinary .lessThan width),
      .classicalOperation (.bit .not),
      .classicalOperation (.bit .and),
      .classicalOperation (.bit .and)]

private def literalExponent (width : Nat) (negative : Bool) :
    ResourcePool (recoveryLiteralModel oracles) :=
  (exponentSign oracles width + exponentMagnitude oracles width negative) +
    exponentTail oracles width

/-- Coincident sign and suffix events are counted once; each unique magnitude event is retained. -/
def literalMergedExponent (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  (exponentSign oracles width +
    (exponentMagnitude oracles width false + exponentMagnitude oracles width true)) +
    exponentTail oracles width

private lemma exponentMax_eq (width : Nat) :
    ResourcePool.max (literalExponent oracles width false) (literalExponent oracles width true) =
      literalMergedExponent oracles width := by
  unfold literalExponent literalMergedExponent
  rw [poolMax_add_right, poolMax_add_left, poolMax_eq_add_of_disjoint]
  intro event
  let copy : Resource.Event (recoveryLiteralModel oracles) :=
    .classicalOperation (.wordUnary .copy width)
  by_cases equal : copy = event
  · right
    subst event
    change ResourcePool.count copy (ResourcePool.ofList
      [.classicalOperation (.wordUnary .complement width),
        .classicalOperation (.wordUnary .increment width)]) = 0
    simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.count_add,
      ResourcePool.count_zero, Nat.add_zero, Nat.add_eq_zero_iff]
    constructor
    all_goals
      exact count_classical_singleton_of_ne oracles (by intro labels; cases labels)
  · left
    change ResourcePool.count event (ResourcePool.singleton copy) = 0
    simp [equal]

private lemma exponent_eq (width : Nat) (negative : Bool) :
    ResourcePool.ofList
      (LatticeCandidateExponent.exponentTrace
        (model := recoveryLiteralModel oracles) width negative) =
      literalExponent oracles width negative := by
  rw [LatticeCandidateExponent.exponentTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_append]
  cases width <;> cases negative <;> rfl

/-- The original comparison and first-accepted copies at the current candidate width. -/
def literalCandidateSelection (width : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.ofList (model := execution)
    [.classicalOperation (.bit .and), .classicalOperation (.bit .and)] +
  ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordUnary .copy width), .classicalOperation (.bit .copy)]

private lemma selection_eq (width : Nat) :
    LatticeCandidateSelector.candidateSelectorEventEnvelope (recoveryLiteralModel oracles) width =
      literalCandidateSelection oracles width := rfl

/-- The zero offset retains the actual fixed slot and both eligible normalization arms. -/
def literalFixedSlot (width modulus : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList (fixedPrefixEvents oracles width) +
    (ResourcePool.ofList (literalScaleEvents oracles width) +
      (literalMergedExponent oracles width +
        ((literalPower oracles modulus width +
          ResourcePool.singleton (model := recoveryLiteralModel oracles)
            (.classicalOperation (.wordBinary .equal modulus))) +
        literalCandidateSelection oracles width)))

private lemma fixedSlot_eq (width modulus : Nat) :
    LatticeCandidateScan.fixedSlotPool (model := recoveryLiteralModel oracles) width modulus =
      literalFixedSlot oracles width modulus := by
  unfold LatticeCandidateScan.fixedSlotPool LatticeCandidateSlotMachine.runtimeEventEnvelope
    literalFixedSlot LatticeCandidateSlotMachine.exponentEnvelope
    LatticeCandidatePowerMachine.runtimeEventEnvelope
  rw [actualPrefix_eq_literal, actualScale_eq_literal, exponent_eq, exponent_eq, exponentMax_eq,
    power_eq,
    selection_eq]
  all_goals rfl

/-- Every actual offset is present in the complete scan without forcing a giant list reduction. -/
lemma runtimeOffsetsEnvelope_eq_literal (width modulus : Nat) :
    LatticeCandidateScan.runtimeOffsetsEnvelope (recoveryLiteralModel oracles) width modulus
      LatticeCandidateScan.offsets.toList =
      ResourcePool.scale 404685 (literalFixedSlot oracles width modulus) +
        ResourcePool.scale 11278533
          (ResourcePool.singleton (model := recoveryLiteralModel oracles)
            (.classicalOperation (.wordUnary .increment width))) +
        ResourcePool.scale 11278533
          (ResourcePool.singleton (model := recoveryLiteralModel oracles)
            (.classicalOperation (.wordUnary .decrement width))) := by
  rw [LatticeCandidateScan.runtimeOffsets_closed_counts, fixedSlot_eq]
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
