/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Layout
import all QuantumAlg.Primitives.MAU.Addition.HRS.Controlled.BorrowedIncrement.Resources
import all QuantumAlg.Components.Encoded.BitGates.Realization

/-!
# Controlled suffix increments on existing borrowed wires
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

private lemma source_onto (length : Nat) :
    Function.Surjective (MAU.Addition.TTK.overflowEncoding length).encode := by
  intro label
  obtain ⟨⟨words, flag⟩, rfl⟩ :=
    (prodEquiv (m := length + length) (n := 1)).surjective label
  obtain ⟨⟨left, right⟩, rfl⟩ := (prodEquiv (m := length) (n := length)).surjective words
  fin_cases flag
  · exact ⟨((left, right), false), rfl⟩
  · exact ⟨((left, right), true), rfl⟩

/-- Actual borrowed, target and control positions within the original two-word-and-flag frame. -/
def suffixPosition (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (index : Fin (MAU.Addition.TTK.overflowEncoding length).width) : Fin (encoding params).width :=
  ⟨if index.val < length then index.val
    else if index.val < length + length then (width params) + (index.val - length)
    else (width params) + (width params), by
      have bounded := index.isLt
      change index.val < length + length + 1 at bounded
      change (if index.val < length then index.val
        else if index.val < length + length then (width params) + (index.val - length)
        else (width params) + (width params)) < (width params) + (width params) + 1
      split_ifs <;> omega⟩

lemma suffixPosition_injective (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) :
    Function.Injective ((suffixPosition params) length fits) := by
  intro left right same
  have positions := congrArg Fin.val same
  have leftBound := left.isLt
  have rightBound := right.isLt
  change left.val < length + length + 1 at leftBound
  change right.val < length + length + 1 at rightBound
  apply Fin.ext
  dsimp only [suffixPosition] at positions
  split_ifs at positions <;> omega

def suffixSubsystem (params : Parameters) (length : Nat) (fits : length ≤ (width params)) :
    WireSubsystem (MAU.Addition.TTK.overflowEncoding length) (encoding params) where
  wires := ⟨(suffixPosition params) length fits, (suffixPosition_injective params) length fits⟩

/-- Every emitted native gate addresses only these existing physical systems. -/
def suffixIncrementGates (params : Parameters) (length : Nat) (fits : length ≤ (width params)) :
    List (GateSpec (encoding params)) :=
  (MAU.Addition.HRS.controlledBorrowedIncrementGates length).map
    (((suffixSubsystem params) length fits).placeGate (source_onto length) (encoding_onto params))

def suffixIncrementProgram (params : Parameters) (length : Nat) (fits : length ≤ (width params)) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty ((suffixIncrementGates params) length fits)

/-- The actual HRS increment acts on its selected two-word subsystem and retains the complement. -/
def suffixIncrementStep (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (state : (Registers params)) : (Registers params) :=
  (((suffixSubsystem params) length fits).full (source_onto length) (encoding_onto params)).step
    (fun pair => (MAU.Addition.HRS.controlledBorrowedIncrementOutput pair.1, pair.2)) state

lemma suffixIncrementGates_step (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) (state : (Registers params)) :
    stepList ((suffixIncrementGates params) length fits) state = (suffixIncrementStep params)
      length fits state := by
  simpa only [suffixIncrementGates, suffixIncrementStep,
    MAU.Addition.HRS.hrsControlledBorrowedIncrement_step] using
      ((suffixSubsystem params) length fits).placeGates_step (source_onto length) (encoding_onto
        params)
        (MAU.Addition.HRS.controlledBorrowedIncrementGates length) state

/-- Exact phases and every borrowed bit are inherited from the actual HRS program. -/
lemma suffixIncrement_realizes (params : Parameters) (length : Nat) (fits : length ≤ (width params))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) ((suffixIncrementProgram params) length fits)
      environment
      ((suffixIncrementStep params) length fits) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _
    ((suffixIncrementGates_step params) length fits) environment

lemma suffixIncrement_events (params : Parameters) (length : Nat) (fits : length ≤ (width params)) :
    ((suffixIncrementGates params) length fits).map (event .empty) =
      (MAU.Addition.HRS.controlledBorrowedIncrementGates length).map (event .empty) := by
  simp only [suffixIncrementGates, List.map_map]
  apply List.map_congr_left
  intro gate _present
  exact ((suffixSubsystem params) length fits).placeGate_event (source_onto length) (encoding_onto
    params) .empty gate

lemma suffixIncrement_eventCost (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) :
    ((suffixIncrementProgram params) length fits).eventCost =
      (MAU.Addition.HRS.controlledBorrowedIncrementProgram length).eventCost := by
  rw [suffixIncrementProgram, MAU.Addition.HRS.controlledBorrowedIncrementProgram,
    programList_eventCost, programList_eventCost, suffixIncrement_events]

/-- The actual selected-word increment uses two CNOTs per borrowed bit. -/
lemma suffixIncrement_cnot_count (params : Parameters) (length : Nat) (fits : length ≤ (width
    params)) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      ((suffixIncrementProgram params) length fits).eventCost = 2 * length := by
  rw [suffixIncrement_eventCost, MAU.Addition.HRS.hrsControlledBorrowedIncrement_cnot_count]

/-- Every lower control, borrowed-wire repair and inverse addition is included. -/
lemma suffixIncrement_toffoli_count (params : Parameters) (length : Nat) (fits : length ≤ (width
    params))
    (lengthAtLeastTwo : 2 ≤ length) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      ((suffixIncrementProgram params) length fits).eventCost = 26 * length - 28 := by
  rw [suffixIncrement_eventCost, MAU.Addition.HRS.hrsControlledBorrowedIncrement_toffoli_count]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
