/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Parallel.Program
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Alignment.Parallel.Counts
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty

/-! # Native event counts of both directions of the paired remainder arithmetic -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel

noncomputable section

open EncodedBit

/-- Exact actual preparation pool, including the full paid metadata address. -/
lemma prepareProgram_nativePool (width : Nat) (positive : 1 ≤ width) :
    (prepareProgram width positive).eventCost =
      (ArithmeticAddress.remainderProgram width positive).eventCost +
        ResourcePool.scale (PermutationBarrelParallel.exchangeCount
          (ArithmeticAlignment.permutation width) (PermutationBarrel.binaryStages width.size))
          (PermutationParallel.nativePairPool .empty) := by
  rw [prepareProgram, UnitaryCircuit.seq_eventCost,
    ArithmeticAlignment.Parallel.pairProgram_nativePool]

/-- Both real preparation directions and the entire native window occur in the same ledger. -/
lemma program_nativePool (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (program width positive signed).eventCost =
      2 • ((ArithmeticAddress.remainderProgram width positive).eventCost +
        ResourcePool.scale (PermutationBarrelParallel.exchangeCount
          (ArithmeticAlignment.permutation width) (PermutationBarrel.binaryStages width.size))
          (PermutationParallel.nativePairPool .empty)) +
        (RemainderWindow.program width signed).eventCost := by
  rw [program, PredicateCompute.program_eventCost, prepareProgram_nativePool]

/-- This same unitary's actual native adjoint retains all native occurrences. -/
lemma inverseProgram_nativePool (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (inverseProgram width positive signed).eventCost =
      (program width positive signed).eventCost := by
  rw [inverseProgram, AlgorithmGate.algorithmGate_emptyAdjoints_eventCost]

/-- Both actual source modes have the same corresponding full forward native ledger. -/
lemma bodyProgram_nativePool (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    (bodyProgram width positive signed).eventCost =
      (program width positive signed).eventCost := by
  cases signed
  · rfl
  · exact inverseProgram_nativePool width positive true

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderAddress.Parallel
