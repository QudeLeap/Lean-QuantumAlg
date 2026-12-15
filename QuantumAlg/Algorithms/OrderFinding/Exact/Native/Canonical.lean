/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Execution.Minimum
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Execution.Minimum

public import QuantumAlg.Algorithms.OrderFinding.Oracle.Canonical
public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Projections
public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Counts
public import QuantumAlg.Util.Nat.ChooseTwo
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Specification
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Endpoint
import all QuantumAlg.Util.Order.Finding.Widths
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # Exact dyadic sampling at the minimum target width -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Canonical

noncomputable section

/-- **Input.** A nonnegative modular base, its least positive order, a modulus
at least two, and a positive phase width whose power of two is divisible by
the order. The target width is the ceiling of the modulus's binary logarithm.

**Output.** A retained index `j = s * (2 ^ t / r)` for an index `s < r`.

**Resource budget.** Independent native gate, quantum and classical storage,
and complete-execution depth budgets for the source sample and retained decoder.

**Success.** The output lies on the exact grid with probability one.

**Source.** [dW19, qcnotes.tex:2243-2251]. -/
@[expose] public def problem (N x t : Nat) :
    Problem (Sampling.Native.Framed.model t (Nat.clog 2 N))
      (Runtime.inputContext (Nat.clog 2 N)) (Runtime.resultContext t (Nat.clog 2 N))
      (.unsignedWord t) :=
  let width := Nat.clog 2 N
  { Witness := Witness N x t width
    valid := fun environment witness state =>
      ∃ source : OrderFinding.Input N x witness.order,
        Runtime.SourceInputs source witness.access state ∧
        environment.quantum = OrderFinding.Native.interpretation witness.access ∧
        0 < t ∧ witness.order ∣ 2 ^ t
    initialization := fun _ _ _ => True
    accepts := fun _ witness _ output => SuccessfulOutcome witness.order output
    successLB := fun _ _ => ⟨1, le_rfl⟩
    states := fun _ _ => []
    resources :=
      { events :=
          let model := Sampling.Native.Framed.model t width
          (t + width) • ResourcePool.singleton (model := model) (.preparation (2 : ℕ+)) +
            ((2 * t + 3 * t.choose 2) • ResourcePool.singleton (model := model)
                (.gate AlgorithmGate.Coordinate.singleQubit) +
              (2 * t.choose 2 + 3 * (t / 2)) • ResourcePool.singleton (model := model)
                (.gate AlgorithmGate.Coordinate.cnot) +
              ResourcePool.singleton (model := model) (.oracle UnitarySource.Coordinate.ordinary)) +
            (t • ResourcePool.singleton (model := model) (.measurement (2 : ℕ+)) +
              ResourcePool.singleton (model := model)
                (.classicalOperation
                  (Resource.ClassicalOpLabel.nominalEncoding (.packFiniteBits t)))) +
            ResourcePool.scale t
              (ResourcePool.singleton (model := model)
                  (.classicalOperation (Resource.ClassicalOpLabel.wordUnary .shiftLeft t)) +
                ResourcePool.singleton (model := model)
                  (.classicalOperation (Resource.ClassicalOpLabel.wordUnary .increment t)))
        resident := SpacePool.ofCounts (kind := .quantum)
          [(.quantumSystems 2, t + width), (.classicalBits, 3 * t + 2 * width + 1)]
        auxiliary := SpacePool.ofCounts (kind := .quantum)
          [(.quantumSystems 2, t + width), (.classicalBits, 3 * t)]
        codeSize :=
          22 * (t * t + 4 * t + 2 * (t / 2) + 4) + 2 * t + 6 + 4 * t + 12 + 6 * t + 4 }
    quantumTimeLimit :=
      (if t + width = 0 then 0 else 1) +
        ((if t = 0 then 0 else 1) + 1 +
          (t + 5 * t.choose 2 + (if t / 2 = 0 then 0 else 3))) + t + 1 + 2 * t }

/-- Canonical target sizing preserves the full interpretation-quantified contract. -/
private lemma complete_correct (N x t : Nat) :
    Algorithm.Solves (algorithm N t) (problem N x t) :=
  NativeEndpoint.algorithm_solves N x t (targetWidth N)

/-- One canonical-width execution solves every admitted true order. -/
@[entrypoint]
public theorem main (N x t : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem N x t) :=
  ⟨algorithm N t, complete_correct N x t⟩

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Canonical
