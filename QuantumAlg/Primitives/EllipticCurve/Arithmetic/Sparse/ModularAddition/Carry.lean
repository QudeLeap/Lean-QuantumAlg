/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Layout
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Resources
import all QuantumAlg.Components.Encoded.BitGates.Realization

/-!
# Native sparse-complement carry on the two-word frame
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

def complementWord (params : Parameters) : Fin (2 ^ (width params)) := ⟨(complement params),
    (complement_lt_capacity params)⟩

/-- The actual HRS carry instructions, each relocated to the fixed two-word frame. -/
def complementCarryGates (params : Parameters) : List (GateSpec (encoding params)) :=
  (MAU.Addition.HRS.carryGates (width params) (complementWord params)).map
    ((carrySubsystem params).placeGate (carryEncoding_onto params) (encoding_onto params))

/-- Compile precisely the relocated native instructions, without allocating a helper word. -/
def complementCarryProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (complementCarryGates params)

/-- Exact coordinate action of the existing carry on its actual selected subsystem. -/
def complementCarryStep (params : Parameters) (state : (Registers params)) : (Registers params) :=
  ((carrySubsystem params).full (carryEncoding_onto params) (encoding_onto params)).step
    (fun pair => (MAU.Addition.HRS.carryOutput (width params) (complementWord params) pair.1,
      pair.2)) state

lemma complementCarryGates_step (params : Parameters) (state : (Registers params)) :
    stepList (complementCarryGates params) state = (complementCarryStep params) state := by
  simpa only [complementCarryGates, complementCarryStep,
    MAU.Addition.HRS.hrsCarry_step] using
    (carrySubsystem params).placeGates_step (carryEncoding_onto params) (encoding_onto params)
      (MAU.Addition.HRS.carryGates (width params) (complementWord params)) state

/-- The same actual native program has the exact full-frame carry action. -/
lemma complementCarry_realizes (params : Parameters) (environment :
    OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (complementCarryProgram params) environment
      (complementCarryStep params) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (complementCarryGates params)
    (complementCarryGates_step params) environment

/-- Every native occurrence is inherited from the actual constant-carry list. -/
lemma complementCarry_events (params : Parameters) :
    (complementCarryGates params).map (event .empty) =
      (MAU.Addition.HRS.carryGates (width params) (complementWord params)).map (event .empty) := by
  simp only [complementCarryGates, List.map_map]
  apply List.map_congr_left
  intro gate _present
  exact (carrySubsystem params).placeGate_event (carryEncoding_onto params) (encoding_onto params)
    .empty gate

/-- The same literal occurrences give the same complete native ledger. -/
lemma complementCarry_eventCost (params : Parameters) : (complementCarryProgram params).eventCost =
    (MAU.Addition.HRS.carryProgram (width params) (complementWord params)).eventCost := by
  rw [complementCarryProgram, MAU.Addition.HRS.carryProgram,
    programList_eventCost, programList_eventCost, complementCarry_events]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
