/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.Trotter.Circuit.Term
public import QuantumAlg.Primitives.Trotter.Circuit.Ordered
public import QuantumAlg.Primitives.Trotter.Circuit.Cost
public import QuantumAlg.Primitives.Trotter.Circuit.Grouped
public import QuantumAlg.Primitives.Trotter.Circuit.Blocks

public import QuantumAlg.Core.Algorithm.Unitary.Approximate.Owned
import all QuantumAlg.Core.Algorithm.Unitary.Approximate.Owned
import all QuantumAlg.Primitives.Trotter.Circuit.Cost
import all QuantumAlg.Primitives.Trotter.Circuit.Ordered

import all QuantumAlg.Primitives.Trotter.Circuit.Size
import all QuantumAlg.Core.Base.Accounting.Space.Uniform
import all QuantumAlg.Core.Algorithm.Unitary.Approximate.Endpoint
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # Exact native product-formula circuits and approximation contracts -/

namespace QuantumAlg.Trotter.SymmetricSimulation
noncomputable section

/-- **Input.** A positive number of supplied owned qubits, a real weighted Pauli
list `H`, nonnegative evolution time `t`, positive repetition count `r`, and
any normalized input jointly correlated with an external reference.
**Output.** All original systems after a unitary within
`t³ C₂(H) / (12r²)` of the independently specified `exp (-itH)` in full-phase
operator norm; the corresponding joint unitary-neighborhood state is required.
**Resource budget.** Writing `m` for list length, `a` for nonempty terms, `s`
for total support weight and `x,y` for total X/Y letters, the literal symmetric
word has `4r(s-a)` CNOTs and `2rm+4rx+12ry` one-qubit instructions. Their sum
bounds quantum time. Resident and auxiliary space each contain the supplied
`n` qubits, with no classical storage or fresh allocation. Static size is at most
`6 + 2m(15n + 10)`, including both half passes and the owned-layout wrapper.
**Success.** Probability one with the complete state requirement for every external reference.
**Source.** Symmetric product formula [CST+21, prelim.tex:30-35] and repeated
commutator bound [CST+21, prefactor.tex:105-114]; native Pauli rotations
[WBA11, h2.arxiv2.tex:384-412]. -/
public def problem {n : Nat} (_hn : 0 < n) (H : PauliSum n) (t : ℝ)
    (ht : 0 ≤ t) (r : Nat) (_hr : 0 < r) :
    Problem (.quantum AlgorithmGate.model .empty)
      (UnitaryExecution.Owned.context (nativeLayout n))
      (UnitaryExecution.Owned.context (nativeLayout n)) .unit where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ =>
    [StateRequirement.approximateUnitary
      (UnitaryExecution.Owned.target
        (UnitaryOperator.reindex (QuantumSignature.qubitsIndexEquiv (n)).symm
          (timeEvolution H.toHamiltonian t)))
      (secondError H t r) (secondError_nonneg H t ht r)]
  resources :=
    { events :=
        let one : Resource.Event (.quantum AlgorithmGate.model .empty) → _ :=
          fun event => ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) event
        r • (2 • ((2 * (weightSum H - activeCount H)) • one (.gate .cnot) +
          activeCount H • one (.gate .singleQubit) +
          (2 * (letterSum H .x + letterSum H .y)) • one (.gate .singleQubit) +
          (4 * letterSum H .y) • one (.gate .singleQubit) +
          (H.terms.length - activeCount H) • one (.gate .singleQubit)))
      resident := SpacePool.ofCounts [(.quantumSystems 2, n)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, n)]
      codeSize :=
        6 + 2 * H.terms.length * (15 * n + 10) }
  quantumTimeLimit :=
    r * (4 * (weightSum H - activeCount H) + 2 * H.terms.length +
      4 * (letterSum H .x + letterSum H .y) + 8 * letterSum H .y)

private lemma layoutSpace (n : Nat) :
    SpacePool.ofQuantumLayout (nativeLayout n) =
      SpacePool.ofCounts [(.quantumSystems 2, n)] :=
  SpacePool.spacePool_ofQuantumLayout_uniform_eq_ofCounts n 2 Fin.val Fin.val_injective

/-- The retained native symmetric word solves the independent approximation problem. -/
@[entrypoint family:=[H, t]]
public theorem main {n : Nat} (hn : 0 < n) (H : PauliSum n) (t : ℝ)
    (ht : 0 ≤ t) (r : Nat) (hr : 0 < r) :
    ∃ candidate : Algorithm (.quantum AlgorithmGate.model .empty)
      (UnitaryExecution.Owned.context (nativeLayout n))
      (UnitaryExecution.Owned.context (nativeLayout n)) .unit,
      candidate.Solves (problem hn H t ht r hr) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨UnitaryExecution.Owned.algorithm (second H t r), ?_⟩
  let original :=
    UnitaryExecution.ApproximateOwned.problem (layout := nativeLayout n)
      (fun _ => UnitaryOperator.reindex (QuantumSignature.qubitsIndexEquiv n).symm
        (timeEvolution H.toHamiltonian t))
      (secondError H t r) (secondError_nonneg H t ht r)
      (r • (2 • passPool H))
      (r * (4 * (weightSum H - activeCount H) + 2 * H.terms.length +
        4 * (letterSum H .x + letterSum H .y) + 8 * letterSum H .y))
      (6 + 2 * H.terms.length * (15 * n + 10))
  have same : problem hn H t ht r hr = original := by
    simp only [original, problem, UnitaryExecution.ApproximateOwned.problem,
      UnitaryExecution.Approximate.problem, layoutSpace, passPool,
      ResourcePool.singleton, Multiset.replicate_one]
  rw [same]
  apply UnitaryExecution.ApproximateOwned.main
  · exact (secondRealization H t ht r hr).error_le
  · exact le_of_eq (by simp [second, secondStep_eventCost])
  · exact second_depth_le H t r
  · have bound := second_size_le H t r
    omega

end
end QuantumAlg.Trotter.SymmetricSimulation
