/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Counts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Time

/-! # Exact native resources of the same sparse Horner placed in the complete point bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native.SparseClean
namespace Resources
noncomputable section
open EncodedBit

/-- Scalar gate ledger of the original complete selected-addition/doubling schedule. -/
def count (params : Sparse.Parameters) (odd : Sparse.modulus params % 2 = 1)
    (coordinate : AlgorithmGate.Coordinate) : Nat :=
  Sparse.width params *
    (ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Sparse.ModularAddition.Controlled.controlledAdditionProgram params).eventCost +
        if coordinate = .toffoli then 2 else 0) +
  (Sparse.width params - 1) *
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Sparse.Doubling.doublingProgram params odd).eventCost

/-- Serial duration of the actual native schedule, including every cleanup instruction. -/
def time (params : Sparse.Parameters) (odd : Sparse.modulus params % 2 = 1) : Nat :=
  Sparse.width params *
    ((Sparse.ModularAddition.Controlled.controlledAdditionGates params).length + 2) +
  (Sparse.width params - 1) * (Sparse.Doubling.doublingGates params odd).length

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)
  (odd : Sparse.modulus params % 2 = 1)
  (outer : EncodedBit (Placement.restEncoding within ports)) (choice : Multiplier)

lemma program_eventCost :
    (program params within ports odd outer choice).eventCost =
      (Sparse.Horner.cleanProgram params odd (savedEncoding params within ports)
        (quantumMultiplier params within ports choice) (outerBit params within ports outer)
        (outer_multiplier_ne params within ports outer choice)).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

lemma program_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (program params within ports odd outer choice).eventCost = count params odd coordinate := by
  rw [program_eventCost]
  cases coordinate with
  | toffoli =>
      exact Sparse.Horner.cleanProgram_toffoli_count params odd _ _ _ _
  | cnot =>
      simpa only [count, reduceCtorEq, ite_false, Nat.add_zero] using
        Sparse.Horner.cleanProgram_cnot_count params odd (savedEncoding params within ports)
          (quantumMultiplier params within ports choice) (outerBit params within ports outer)
          (outer_multiplier_ne params within ports outer choice)
  | singleQubit =>
      simpa only [count, reduceCtorEq, ite_false, Nat.add_zero] using
        Sparse.Horner.cleanProgram_x_count params odd (savedEncoding params within ports)
          (quantumMultiplier params within ports choice) (outerBit params within ports outer)
          (outer_multiplier_ne params within ports outer choice)

lemma program_time :
    (program params within ports odd outer choice).evaluatedEventDepth
      Resource.Event.quantumDuration = time params odd := by
  exact ((Placement.layout within ports).place_evaluatedEventDepth
    (Sparse.Horner.cleanProgram params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice)) Resource.Event.quantumDuration).trans
    (Sparse.Horner.cleanProgram_quantumTime params odd _ _ _ _)
end
end Resources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native.SparseClean
