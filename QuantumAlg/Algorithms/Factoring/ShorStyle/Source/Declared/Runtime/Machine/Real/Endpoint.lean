/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Zero
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-!
# Actual width-only Shor run at the real failure target

The caller supplies its original full-width stored modulus. Public capacity
alone fixes the physical bank, classical layouts and declared oracle family.
Positive counts execute the complete paid round and actual first-success
feedback. Zero executes the same original initializer and terminal pack.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat)

private abbrev geometry := CapacityZero.geometryIndex width

/-- The actual same prepared bank and persistent registers used by the original machine. -/
abbrev bank : RuntimeCtx .quantum := Initialized.bank base noQuantum (geometry width)

private lemma bankWires : (CapacityQuery.layout width).wires =
    (bank base noQuantum width).quantumLayout.wires := by
  have canonical : (DeclaredSource.Runtime.layout (geometry width)).wires =
      (CapacityQuery.layout width).wires := by
    unfold DeclaredSource.Runtime.layout bankQubits phaseBits CapacityQuery.layout
    rw [CapacityZero.geometry_width]
  exact canonical.symm.trans ((Initialized.bank_wires base noQuantum (geometry width)).symm.trans
    (bank base noQuantum width).quantumLayout_wires.symm)

private def readyAt (n targetWidth : Nat) (capacity : modulusBits n = targetWidth) :
    Circuit (CapacityQuery.model targetWidth) base (Initialized.bank base noQuantum n) :=
  let codeAt := fun w => Circuit (CapacityQuery.model w) base (Initialized.bank base noQuantum n)
  cast (congrArg codeAt capacity) (Initialized.ready base noQuantum n : codeAt (modulusBits n))

/-- Only the public geometric width is used by the original zero-bank initializer. -/
def ready : Circuit (CapacityQuery.model width) base (bank base noQuantum width) :=
  readyAt base noQuantum (geometry width) width (CapacityZero.geometry_width width)

private def refsAt (n targetWidth : Nat) (capacity : modulusBits n = targetWidth) :
    CapacityRound.FeedbackRefs (Initialized.bank base noQuantum n) targetWidth :=
  let cells := Initialized.cells base noQuantum n
  let initial : CapacityRound.FeedbackRefs (Initialized.bank base noQuantum n) (modulusBits n) :=
    { result := Initialized.result base noQuantum n
      selector :=
        { selection := { accepted := cells.accepted, selected := cells.selected }
          unpacked := cells.candidate } }
  cast (congrArg (CapacityRound.FeedbackRefs (Initialized.bank base noQuantum n)) capacity)
    initial

/-- The same original option slot and first-success registers are used on every real round. -/
def refs : CapacityRound.FeedbackRefs (bank base noQuantum width) width :=
  refsAt base noQuantum (geometry width) width (CapacityZero.geometry_width width)

private def liftStorageInput (n : Nat) {shape : CShape} (input : CInputRef base shape) :
    CInputRef (Persistent.context base n) shape :=
  let first := input.underRetained base.canonicalFreshKey
    (.option (.unsignedWord (modulusBits n))) base.canonicalFreshKey_fresh
  let second := first.underRetained (Persistent.resultContext base n).canonicalFreshKey
    (.product .bit (.unsignedWord (modulusBits n)))
    (Persistent.resultContext base n).canonicalFreshKey_fresh
  let third := second.underRetained (Persistent.candidateContext base n).canonicalFreshKey
    .bit (Persistent.candidateContext base n).canonicalFreshKey_fresh
  let fourth := third.underRetained (Persistent.acceptedContext base n).canonicalFreshKey
    (.unsignedWord (modulusBits n)) (Persistent.acceptedContext base n).canonicalFreshKey_fresh
  fourth.underRetained (Persistent.selectedContext base n).canonicalFreshKey
    .bit (Persistent.selectedContext base n).canonicalFreshKey_fresh

private def liftBankInput (n : Nat) {shape : CShape} (input : CInputRef base shape) :
    CInputRef (Initialized.bank base noQuantum n) shape :=
  (liftStorageInput base n input).underOwnedLayout (Persistent.context base n).canonicalFreshKey
    (DeclaredSource.Runtime.layout n) (Persistent.context base n).canonicalFreshKey_fresh
    (allocationDisjoint (Persistent.context base n)
      (Initialized.noQuantumStorage base noQuantum n) n)

/-- Lift the original structural input through the five real heads and owned zero bank. -/
def liftInput {shape : CShape} (input : CInputRef base shape) :
    CInputRef (bank base noQuantum width) shape :=
  liftBankInput base noQuantum (geometry width) input

/-- Complete live storage after the requested chronological attempts. -/
abbrev post (count : Nat) : RuntimeCtx .quantum :=
  CapacityLoop.context (bank base noQuantum width) width count

/-- The output of every nonzero count is read from its only actual final option pack. -/
def runAtCount (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) :
    (count : Nat) → AlgorithmRun (CapacityQuery.model width) base (post base noQuantum width count)
      (.option (.unsignedWord width))
  | 0 => CapacityZero.run base noQuantum width positive
  | count + 1 =>
      { code := .seq (ready base noQuantum width)
          (CapacityLoop.code (liftInput base noQuantum width modulus)
            (refs base noQuantum width) (bankWires base noQuantum width) (count + 1))
        output := Output.all (post base noQuantum width (count + 1))
          (.read (.storage (CapacityLoop.finalFeedback (count + 1)
            (refs base noQuantum width)).result.toCStorageRef)) }

/-- Public real accuracy chooses the actual count, including the original zero-round case. -/
def run (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (target : Real) :
    AlgorithmRun (CapacityQuery.model width) base
      (post base noQuantum width (CapacityCalibration.shorCount width target))
      (.option (.unsignedWord width)) :=
  runAtCount base noQuantum width positive modulus (CapacityCalibration.shorCount width target)

/-- Targets at least one use exactly the accepted model's real zero-round syntax. -/
lemma run_large_target (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) {target : Real}
    (large : 1 ≤ target) :
    HEq (run base noQuantum width positive modulus target)
      (CapacityZero.run base noQuantum width positive) := by
  have zeroRun (count : Nat) (empty : count = 0) :
      HEq (runAtCount base noQuantum width positive modulus count)
        (CapacityZero.run base noQuantum width positive) := by
    subst count
    rfl
  exact zeroRun _ (CapacityZero.count_eq_zero width positive large)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
