/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Good
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Guard
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Good.Route
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation

/-!
# The actual recovery scope supplies its own key separation

The order guard, power, left and right GCDs and verifier have the separation
required by their real Store laws. The facts follow from the actual
fourteen allocated cells and the existing caller-reference transport.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace ClassicalRoutines

variable {caller inner : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells inner (fields width)) (transport : Transport caller inner)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (parameter : CInputRef caller (ParameterShape width))
    (phase : CInputRef caller (.bits (2 * width)))
    (output : CWriteRef caller (.option (.unsignedWord width)))

private abbrev placed := refs cells transport modulus parameter phase output

private lemma distinct_keys (distinct : cells.Distinct) (left right : Fin 14)
    (different : left ≠ right) : (cellAt cells left).ref.key ≠ (cellAt cells right).ref.key :=
  fun same => different (workspaceCells_cellAt_key_injective cells distinct same)

private lemma separate_local (distinct : cells.Distinct) (left right : Fin 14)
    (different : left ≠ right) : (cellAt cells left).ref.key ∉
      (CapacityRecovery.read (cellAt cells right).ref).storageKeys :=
  fun same => distinct_keys cells distinct left right different (List.mem_singleton.mp same)

private lemma separate_caller (separated : cells.TransportSeparated transport)
    (index : Fin 14) {shape : CShape} (input : CInputRef caller shape) :
    (cellAt cells index).ref.key ∉ (transport.liftInput input).storageKeys :=
  Cells.workspaceCells_cellAt_transport_avoids cells transport separated input index

/-- Both paid range and remainder satisfy the real placement contracts. -/
lemma actual_verifier_separated (distinct : cells.Distinct)
    (separated : cells.TransportSeparated transport) :
    PaidVerification.Separation
      (CapacityRecovery.verification (placed cells transport modulus parameter phase output)) := by
  let candidate := CapacityRecovery.read (cellAt cells 7).ref
  let callerModulus := transport.liftInput modulus
  have lower : (cellAt cells 10).ref.key ∉
      (CInputRef.product candidate callerModulus).storageKeys := by
    intro present
    rcases List.mem_append.mp present with fromCandidate | fromModulus
    · exact separate_local cells distinct 10 7 (by decide) fromCandidate
    · exact separate_caller cells transport separated 10 modulus fromModulus
  have upper : (cellAt cells 11).ref.key ∉
      (CInputRef.product candidate callerModulus).storageKeys := by
    intro present
    rcases List.mem_append.mp present with fromCandidate | fromModulus
    · exact separate_local cells distinct 11 7 (by decide) fromCandidate
    · exact separate_caller cells transport separated 11 modulus fromModulus
  exact
    { lowerFree := lower
      upperFree := upper
      lowerZero := separate_local cells distinct 10 8 (by decide)
      upperZero := separate_local cells distinct 11 8 (by decide)
      distinct := distinct_keys cells distinct 11 10 (by decide)
      remainder :=
        { numeratorAvoidsDivision := separate_caller cells transport separated 12 modulus
          divisorAvoidsDivision := separate_local cells distinct 12 7 (by decide)
          zeroAvoidsDivision := separate_local cells distinct 12 8 (by decide)
          divisionAvoidsAccepted := separate_local cells distinct 10 12 (by decide)
          zeroAvoidsAccepted := separate_local cells distinct 10 8 (by decide) } }

/-- Actual relative key geometry for the five paid guard instructions. -/
lemma actual_guard_separated (distinct : cells.Distinct) :
    CapacityRecovery.OrderCheckSeparated (placed cells transport modulus parameter phase output) :=
  { zeroOrder := distinct_keys cells distinct 3 2 (by decide)
    acceptedOrder := distinct_keys cells distinct 10 2 (by decide)
    positiveOrder := distinct_keys cells distinct 11 2 (by decide)
    acceptedZero := distinct_keys cells distinct 10 3 (by decide)
    positiveAccepted := distinct_keys cells distinct 11 10 (by decide) }

/-- The paid power's two allocated cells preserve the real verifier operands. -/
lemma actual_power_frame (distinct : cells.Distinct)
    (separated : cells.TransportSeparated transport) :
    CapacityRecovery.PowerFrame (placed cells transport modulus parameter phase output) :=
  { halfModulus := separate_caller cells transport separated 4 modulus
    powerModulus := separate_caller cells transport separated 5 modulus
    halfOne := separate_local cells distinct 4 9 (by decide)
    powerOne := separate_local cells distinct 5 9 (by decide)
    halfZero := separate_local cells distinct 4 8 (by decide)
    powerZero := separate_local cells distinct 5 8 (by decide) }

/-- The actual left and right computations share the same preserved caller modulus and constants. -/
lemma actual_selection_frame (distinct : cells.Distinct)
    (separated : cells.TransportSeparated transport) :
    CapacityRecovery.SelectionFrame (placed cells transport modulus parameter phase output) :=
  { adjacentModulus := separate_caller cells transport separated 6 modulus
    candidateModulus := separate_caller cells transport separated 7 modulus
    adjacentOne := separate_local cells distinct 6 9 (by decide)
    candidateOne := separate_local cells distinct 7 9 (by decide)
    adjacentZero := separate_local cells distinct 6 8 (by decide)
    candidateZero := separate_local cells distinct 7 8 (by decide)
    lowerModulus := separate_caller cells transport separated 10 modulus
    upperModulus := separate_caller cells transport separated 11 modulus
    divisionModulus := separate_caller cells transport separated 12 modulus
    lowerOne := separate_local cells distinct 10 9 (by decide)
    upperOne := separate_local cells distinct 11 9 (by decide)
    divisionOne := separate_local cells distinct 12 9 (by decide)
    divisionZero := separate_local cells distinct 12 8 (by decide) }

private lemma two_free {shape : CShape} (input : CInputRef inner shape) {a b : StorageKey}
    (first : a ∉ input.storageKeys) (second : b ∉ input.storageKeys) :
    CapacityRecovery.freeRead [a, b] input := by
  intro key member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact first
  · exact second

private lemma three_free {shape : CShape} (input : CInputRef inner shape) {a b c : StorageKey}
    (first : a ∉ input.storageKeys) (second : b ∉ input.storageKeys)
    (third : c ∉ input.storageKeys) : CapacityRecovery.freeRead [a, b, c] input := by
  intro key member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact first
  · exact second
  · exact third

/-- The actual placement preserves sampler, phase, base and modulus across the odd route. -/
lemma actual_odd_frame (distinct : cells.Distinct)
    (separated : cells.TransportSeparated transport) :
    CapacityRecovery.OddRouteFrame (placed cells transport modulus parameter phase output) := by
  let outside {shape : CShape} (input : CInputRef caller shape) (index : Fin 14) :=
    separate_caller cells transport separated index input
  let inside (write read : Fin 14) (different : write ≠ read) :=
    separate_local cells distinct write read different
  exact
    { oneZero := inside 9 8 (by decide)
      initializeModulus := two_free _ (outside modulus 8) (outside modulus 9)
      initializeParameter := two_free _ (outside parameter 8) (outside parameter 9)
      initializePhase := two_free _ (outside phase 8) (outside phase 9)
      prefixPhase := outside phase 0
      prefixModulus := three_free _ (outside modulus 0) (outside modulus 1) (outside modulus 2)
      prefixOne := three_free _ (inside 0 9 (by decide)) (inside 1 9 (by decide))
        (inside 2 9 (by decide))
      prefixZero := three_free _ (inside 0 8 (by decide)) (inside 1 8 (by decide))
        (inside 2 8 (by decide))
      orderBase := inside 1 0 (by decide)
      expandedBase := inside 2 0 (by decide)
      guardModulus := three_free _ (outside modulus 3) (outside modulus 10) (outside modulus 11)
      guardBase := three_free _ (inside 3 0 (by decide)) (inside 10 0 (by decide))
        (inside 11 0 (by decide))
      guardExpanded := three_free _ (inside 3 2 (by decide)) (inside 10 2 (by decide))
        (inside 11 2 (by decide))
      guardOne := three_free _ (inside 3 9 (by decide)) (inside 10 9 (by decide))
        (inside 11 9 (by decide))
      guardZero := three_free _ (inside 3 8 (by decide)) (inside 10 8 (by decide))
        (inside 11 8 (by decide)) }

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
