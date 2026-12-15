/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix

/-!
# Native high-word increments controlled by the original target low bit

The selected high word excludes the original least significant target bit.
That original bit controls the increment. The original source word provides
arbitrary dirty borrowing, and the reduction flag lies outside the subsystem.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

/-- Place high-word increment, dirty borrowing and low-bit control on distinct existing wires. -/
def evenSuffixPosition (params : Parameters) (length : Nat) (fits : length < width params)
    (index : Fin (MAU.Addition.TTK.overflowEncoding length).width) :
    Fin (encoding params).width :=
  ⟨if index.val < length then index.val
    else if index.val < length + length then width params + (index.val - length)
    else width params + width params - 1, by
      have bounded := index.isLt
      change index.val < length + length + 1 at bounded
      change (if index.val < length then index.val
        else if index.val < length + length then width params + (index.val - length)
        else width params + width params - 1) < width params + width params + 1
      have positive := atLeastTwo params
      split_ifs <;> omega⟩

lemma evenSuffixPosition_injective (params : Parameters) (length : Nat)
    (fits : length < width params) :
    Function.Injective (evenSuffixPosition params length fits) := by
  intro left right same
  have positions := congrArg Fin.val same
  have leftBound := left.isLt
  have rightBound := right.isLt
  change left.val < length + length + 1 at leftBound
  change right.val < length + length + 1 at rightBound
  apply Fin.ext
  dsimp only [evenSuffixPosition] at positions
  have positive := atLeastTwo params
  split_ifs at positions <;> omega

def evenSuffixSubsystem (params : Parameters) (length : Nat) (fits : length < width params) :
    WireSubsystem (MAU.Addition.TTK.overflowEncoding length) (encoding params) where
  wires :=
    ⟨evenSuffixPosition params length fits, evenSuffixPosition_injective params length fits⟩

/-- Every native borrowed-bit restoration instruction remains on the original subsystem. -/
def evenSuffixGates (params : Parameters) (length : Nat) (fits : length < width params) :
    List (GateSpec (encoding params)) :=
  (MAU.Addition.HRS.controlledBorrowedIncrementGates length).map
    ((evenSuffixSubsystem params length fits).placeGate (ModularAddition.source_onto length)
      (encoding_onto params))

def evenSuffixProgram (params : Parameters) (length : Nat) (fits : length < width params) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (evenSuffixGates params length fits)

/-- The literal selected action retains the complete unused physical complement. -/
def evenSuffixStep (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) : Registers params :=
  ((evenSuffixSubsystem params length fits).full (ModularAddition.source_onto length)
    (encoding_onto params)).step
    (fun pair => (MAU.Addition.HRS.controlledBorrowedIncrementOutput pair.1, pair.2)) state

lemma evenSuffixGates_step (params : Parameters) (length : Nat) (fits : length < width params)
    (state : Registers params) :
    stepList (evenSuffixGates params length fits) state =
      evenSuffixStep params length fits state := by
  simpa only [evenSuffixGates, evenSuffixStep,
    MAU.Addition.HRS.hrsControlledBorrowedIncrement_step] using
      (evenSuffixSubsystem params length fits).placeGates_step
        (ModularAddition.source_onto length) (encoding_onto params)
        (MAU.Addition.HRS.controlledBorrowedIncrementGates length) state

/-- The actual native action preserves phases on the full original frame. -/
lemma evenSuffix_realizes (params : Parameters) (length : Nat) (fits : length < width params)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (evenSuffixProgram params length fits) environment
      (evenSuffixStep params length fits) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _
    (evenSuffixGates_step params length fits) environment

lemma evenSuffix_events (params : Parameters) (length : Nat) (fits : length < width params) :
    (evenSuffixGates params length fits).map (event .empty) =
      (MAU.Addition.HRS.controlledBorrowedIncrementGates length).map (event .empty) := by
  simp only [evenSuffixGates, List.map_map]
  apply List.map_congr_left
  intro gate _present
  exact (evenSuffixSubsystem params length fits).placeGate_event
    (ModularAddition.source_onto length) (encoding_onto params) .empty gate

/-- Exact native accounting includes all dirty borrowing and all restoration. -/
lemma evenSuffix_eventCost (params : Parameters) (length : Nat) (fits : length < width params) :
    (evenSuffixProgram params length fits).eventCost =
      (MAU.Addition.HRS.controlledBorrowedIncrementProgram length).eventCost := by
  rw [evenSuffixProgram, MAU.Addition.HRS.controlledBorrowedIncrementProgram,
    programList_eventCost, programList_eventCost, evenSuffix_events]

lemma evenSuffix_cnot_count (params : Parameters) (length : Nat) (fits : length < width params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (evenSuffixProgram params length fits).eventCost = 2 * length := by
  rw [evenSuffix_eventCost, MAU.Addition.HRS.hrsControlledBorrowedIncrement_cnot_count]

/-- The all-width native formula retains zero- and one-bit suffixes without extra assumptions. -/
lemma evenSuffix_toffoli_count (params : Parameters) (length : Nat)
    (fits : length < width params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (evenSuffixProgram params length fits).eventCost =
        2 * length + 20 * (length - 1) + 4 * (length - 2) := by
  rw [evenSuffix_eventCost, MAU.Addition.HRS.hrsControlledBorrowedIncrement_toffoli_count]

lemma evenSuffix_x_count (params : Parameters) (length : Nat) (fits : length < width params) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (evenSuffixProgram params length fits).eventCost = 0 := by
  rw [evenSuffix_eventCost, MAU.Addition.HRS.hrsControlledBorrowedIncrement_x_count]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
