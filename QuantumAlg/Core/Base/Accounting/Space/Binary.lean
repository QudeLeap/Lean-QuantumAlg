/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Core.Base.Accounting.Space

/-! # Physical and classical peaks for a binary quantum bank -/

namespace QuantumAlg.SpacePool

/-- A peak below a binary bank's allowance has the indicated dimensional and classical bounds. -/
public lemma binary_bank_peak_bounds {peak : SpacePool .quantum} {qubits bits : Nat}
    (bound : peak ≤ ofCounts [(.quantumSystems 2, qubits), (.classicalBits, bits)]) :
    (∀ dimension : ℕ+, Nat.le (peak (.quantumSystems dimension))
      (if 2 = dimension then qubits else 0)) ∧ Nat.le (peak .classicalBits) bits := by
  have atAxis (axis : SpaceAxis .quantum) :
      Nat.le (peak axis) (ofCounts [(.quantumSystems 2, qubits), (.classicalBits, bits)] axis) :=
    bound axis
  have transport {a b c : Nat} (h : Nat.le a b) (e : b = c) : Nat.le a c := e ▸ h
  constructor
  · intro dimension
    apply transport (atAxis (.quantumSystems dimension))
    by_cases same : (2 : ℕ+) = dimension <;> simp [ofCounts, same]
  · exact transport (atAxis .classicalBits) (by simp [ofCounts])

end QuantumAlg.SpacePool
