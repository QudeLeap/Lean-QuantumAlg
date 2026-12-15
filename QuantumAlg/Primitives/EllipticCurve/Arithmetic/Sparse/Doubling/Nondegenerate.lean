/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Intermediate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Correction.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Cleanup.Program

/-! # Literal nondegenerate doubling program on the unchanged two-word-and-flag frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

def nondegenerateGates (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) : List (GateSpec (encoding params)) :=
  rotationGates params ++
    evenFamilyGates params (complement_odd_of_modulus_odd params odd) ++
      complementCarryGates params ++ Correction.correctionGates params ++
        Cleanup.cleanupGates params certificate

def nondegenerateProgram (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (nondegenerateGates params odd certificate)

def nondegenerateStep (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) (state : Registers params) : Registers params :=
  Cleanup.cleanupStep params certificate
    (Correction.correctionStep params
      (complementCarryStep params
        (evenFamilyStep params (complement_odd_of_modulus_odd params odd)
          (stepList (rotationGates params) state))))

lemma nondegenerateGates_step (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) (state : Registers params) :
    stepList (nondegenerateGates params odd certificate) state =
      nondegenerateStep params odd certificate state := by
  simp only [nondegenerateGates, stepList_append, evenFamilyGates_step,
    complementCarryGates_step, Correction.correctionGates_step,
    nondegenerateStep, Cleanup.cleanupStep]

lemma nondegenerate_realizes (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (nondegenerateProgram params odd certificate)
      environment (nondegenerateStep params odd certificate) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty
    (nondegenerateGates params odd certificate)
    (nondegenerateGates_step params odd certificate) environment

/-- All five actually executed native blocks remain in the resource ledger. -/
lemma nondegenerate_event_count (params : Parameters) (odd : modulus params % 2 = 1)
    (certificate : Cleanup.Certificate params)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (nondegenerateProgram params odd certificate).eventCost =
      ResourcePool.count focus (rotationProgram params).eventCost +
      ResourcePool.count focus
        (evenFamilyProgram params (complement_odd_of_modulus_odd params odd)).eventCost +
      ResourcePool.count focus (complementCarryProgram params).eventCost +
      ResourcePool.count focus (Correction.correctionProgram params).eventCost +
      ResourcePool.count focus (Cleanup.cleanupProgram params certificate).eventCost := by
  simp only [nondegenerateProgram, nondegenerateGates, rotationProgram, evenFamilyProgram,
    complementCarryProgram, Correction.correctionProgram, Cleanup.cleanupProgram,
    programList_eventCost, List.map_append, ResourcePool.count_ofList, List.count_append,
    Nat.add_assoc]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
