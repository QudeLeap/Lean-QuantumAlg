/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint
public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint

/-! # Independent resource coordinates of the original exact-grid operation -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint
noncomputable section

/-- The literal allowances hold for the same exact-grid algorithm and measured output. -/
public lemma algorithm_solves (N x t width : Nat) :
    Algorithm.Solves (algorithm t width) (problem N x t width) :=
  complete_correct N x t width

/-- Resident space includes all three phase words and the two actual borrowed inputs. -/
public lemma exactOrderFinding_problem_resident_classical (N x t width : Nat) :
    (problem N x t width).resources.resident .classicalBits = 3 * t + 2 * width + 1 := by
  simp [problem, SpacePool.ofCounts]

/-- Only the three retained phase-width words contribute to auxiliary classical storage. -/
public lemma exactOrderFinding_problem_auxiliary_classical (N x t width : Nat) :
    (problem N x t width).resources.auxiliary .classicalBits = 3 * t := by
  simp [problem, SpacePool.ofCounts]

/-- Resident and auxiliary quantum counts agree on every physical dimension. -/
public lemma exactOrderFinding_problem_quantum_systems (N x t width : Nat) (dimension : ℕ+) :
    (problem N x t width).resources.resident (.quantumSystems dimension) =
      (if (2 : ℕ+) = dimension then t + width else 0) ∧
    (problem N x t width).resources.auxiliary (.quantumSystems dimension) =
      (if (2 : ℕ+) = dimension then t + width else 0) := by
  simp [problem, SpacePool.ofCounts]

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint
