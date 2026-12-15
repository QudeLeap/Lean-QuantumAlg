/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
public import QuantumAlg.Core.Base.Accounting.Weighted
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Budget

/-! # The generated solver's native resource limits at every retry count -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

/-- The gate coordinate ranges over single-qubit gates, CNOT and Toffoli. -/
public structure Limits where
  /-- Exact peak number of resident qubits, also bounding auxiliary qubits. -/
  qubits : Nat
  /-- Gate count bound for each coordinate of the native gate set. -/
  gates : AlgorithmGate.Coordinate → Nat
  /-- Quantum time for the entire run, including retries. -/
  quantumTime : Nat
  /-- Peak number of resident classical bits. -/
  residentBits : Nat
  /-- Peak number of auxiliary classical bits. -/
  auxiliaryBits : Nat
  /-- Classical operation count, including sampling and verification. -/
  operations : Nat
  /-- Depth bound when each event has unit weight. -/
  depth : Nat
  /-- Static size of the generated code across all branches. -/
  codeSize : Nat

/-- Each limit is obtained from the field and capacities independently of execution. -/
public def ceilings (p w s : Nat) (count : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) : Limits where
  qubits := FixedPrime.qubits w count
  gates := FixedPrime.gates ⟨p, w, prime, large, fits⟩ s count
  quantumTime := FixedPrime.quantumTime ⟨p, w, prime, large, fits⟩ s count
  residentBits := FixedPrime.residentBits w s count
  auxiliaryBits := FixedPrime.auxiliaryBits w s count
  operations := FixedPrime.operations w s count
  depth := ResourcePool.weightedCount (fun _ => 1)
    (FixedPrime.events ⟨p, w, prime, large, fits⟩ s count)
  codeSize := FixedPrime.staticSize ⟨p, w, prime, large, fits⟩ s count

variable (p w s : Nat) (count : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)

/-- The size limit includes the complete syntax of all branches. -/
public lemma static_size :
    (algorithmAt p w s count prime large fits).run.code.size ≤
      (ceilings p w s count prime large fits).codeSize :=
  FixedPrime.static_size_le ⟨p, w, prime, large, fits⟩ s count

/-- All scalar bounds hold together, on the same path, without a support restriction. -/
public lemma all_paths
    (path : (algorithmAt p w s count prime large fits).run.code.Path) :
    let code := (algorithmAt p w s count prime large fits).run.code
    let limit := ceilings p w s count prime large fits
    (∀ d : ℕ+,
      let n := if (2 : ℕ+) = d then limit.qubits else 0
      code.peakResidentSpace path (.quantumSystems d) = n ∧
        code.peakAuxiliarySpace path (.quantumSystems d) ≤ n) ∧
    (∀ gate : AlgorithmGate.Coordinate,
      ResourcePool.count (model := (.quantum AlgorithmGate.model .empty BitWord.model))
        (.gate gate) (code.resourcePool path) ≤ limit.gates gate) ∧
    code.quantumTime path ≤ limit.quantumTime ∧
    code.peakResidentSpace path .classicalBits ≤ limit.residentBits ∧
    code.peakAuxiliarySpace path .classicalBits ≤ limit.auxiliaryBits ∧
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (code.resourcePool path) ≤ limit.operations ∧
    code.depth (fun _ => 1) path ≤ limit.depth := by
  let F : FixedPrime.Field := ⟨p, w, prime, large, fits⟩
  have native := FixedPrime.native_bounds F s count
  have bits := FixedPrime.classical_peaks F s count path
  exact ⟨FixedPrime.quantum_peaks F s count path, fun gate => native.count gate path,
    native.clock path, bits.1, bits.2, FixedPrime.classical_work F s count path,
    FixedPrime.whole_depth F s count path (fun _ => 1)⟩

/-- The exact resident peak depends only on the field capacity and whether there is an attempt. -/
public lemma qubits_positive (positive : 0 < count) :
    (ceilings p w s count prime large fits).qubits =
      3 * w + 6 * w.size + 32 + (15 - 2 * (w.size + 1)) := by
  cases count with
  | zero => exact False.elim ((Nat.lt_irrefl _) positive)
  | succ => rfl

end

end QuantumAlg.EllipticCurve.LogicalResources
