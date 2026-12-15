/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Layout
import all QuantumAlg.Components.Encoded.BitGates.Dirty.Control

/-! # Native original-low-bit controlled comparison with complete dirty-work restoration -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

def comparisonGates (params : Parameters) (certificate : Certificate params) :
    List (GateSpec (encoding params)) :=
  (MAU.Addition.HRS.carryGates (highWidth params) (comparisonConstant params certificate)).map
    ((comparisonSubsystem params certificate).placeGate (high_onto params) (encoding_onto params))

def comparisonStep (params : Parameters) (certificate : Certificate params)
    (state : Registers params) : Registers params :=
  ((comparisonSubsystem params certificate).full (high_onto params) (encoding_onto params)).step
    (fun pair =>
      (MAU.Addition.HRS.carryOutput (highWidth params) (comparisonConstant params certificate)
        pair.1, pair.2)) state

lemma doublingCleanupComparisonGates_step (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    stepList (comparisonGates params certificate) state =
      comparisonStep params certificate state := by
  simpa only [comparisonGates, comparisonStep, MAU.Addition.HRS.hrsCarry_step] using
    (comparisonSubsystem params certificate).placeGates_step (high_onto params)
      (encoding_onto params)
      (MAU.Addition.HRS.carryGates (highWidth params) (comparisonConstant params certificate)) state

private lemma placed_gate_disjoint (params : Parameters) (certificate : Certificate params)
    (observed : EncodedBit (encoding params))
    (outside : observed.wire ∉ Set.range (comparisonSubsystem params certificate).wires)
    (gate : GateSpec (MAU.Addition.HRS.carryEncoding (highWidth params))) :
    bitDisjoint observed
      ((comparisonSubsystem params certificate).placeGate (high_onto params)
        (encoding_onto params) gate) := by
  have different (bit : EncodedBit (MAU.Addition.HRS.carryEncoding (highWidth params))) :
      ((comparisonSubsystem params certificate).placeBit (high_onto params)
        (encoding_onto params) bit).wire ≠ observed.wire := by
    rw [(comparisonSubsystem params certificate).placeBit_wire
      (high_onto params) (encoding_onto params)]
    intro same
    exact outside ⟨bit.wire, same⟩
  cases gate with
  | x bit => exact different bit
  | cnot source target separated => exact ⟨different source, different target⟩
  | toffoli first second target fs ft st =>
      exact ⟨different first, different second, different target⟩

private lemma low_disjoint (params : Parameters) (certificate : Certificate params)
    (gate : GateSpec (encoding params)) (present : gate ∈ comparisonGates params certificate) :
    bitDisjoint (targetLow params) gate := by
  obtain ⟨original, _present, rfl⟩ := List.mem_map.mp present
  exact placed_gate_disjoint params certificate (targetLow params)
    (low_outside params certificate) original

private lemma work_disjoint (params : Parameters) (certificate : Certificate params)
    (gate : GateSpec (encoding params)) (present : gate ∈ comparisonGates params certificate) :
    bitDisjoint (controlWork params certificate) gate := by
  obtain ⟨original, _present, rfl⟩ := List.mem_map.mp present
  exact placed_gate_disjoint params certificate (controlWork params certificate)
    (work_outside params certificate) original

/-- The actual four-Toffoli lowering restores arbitrary original source work at every use. -/
def selectedComparisonGates (params : Parameters) (certificate : Certificate params) :
    List (GateSpec (encoding params)) :=
  listWithDirtyControl (targetLow params) (controlWork params certificate)
    (comparisonGates params certificate) (low_disjoint params certificate)
    (work_disjoint params certificate) (low_work_ne params certificate)

lemma selectedComparisonGates_step (params : Parameters) (certificate : Certificate params)
    (state : Registers params) :
    stepList (selectedComparisonGates params certificate) state =
      if (targetLow params).get state then comparisonStep params certificate state else state := by
  rw [selectedComparisonGates, listWithDirtyControl_step, doublingCleanupComparisonGates_step]

private lemma low_reduction_ne (params : Parameters) :
    (targetLow params).wire ≠ (reductionBit params).wire := by
  intro same
  have positions := congrArg Fin.val same
  change width params + (width params - 1 - 0) = width params + width params at positions
  have positive := atLeastTwo params
  omega

def cleanupGates (params : Parameters) (certificate : Certificate params) :
    List (GateSpec (encoding params)) :=
  selectedComparisonGates params certificate ++
    [.cnot (targetLow params) (reductionBit params) (low_reduction_ne params)]

def cleanupProgram (params : Parameters) (certificate : Certificate params) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (cleanupGates params certificate)

def cleanupStep (params : Parameters) (certificate : Certificate params) :
    Registers params → Registers params := stepList (cleanupGates params certificate)

lemma cleanup_realizes (params : Parameters) (certificate : Certificate params)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (cleanupProgram params certificate) environment
      (cleanupStep params certificate) :=
  realizesList (QubitLayout.canonical _) .empty (cleanupGates params certificate) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling.Cleanup
