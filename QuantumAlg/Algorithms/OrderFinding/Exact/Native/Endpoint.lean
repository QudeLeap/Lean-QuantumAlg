/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Specification
public import QuantumAlg.Core.Algorithm.Solves
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Resources
import all QuantumAlg.Algorithms.OrderFinding.Native.Size
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Depth
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Specification

/-! # Complete exact-grid output from the stored-input implementation -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint

noncomputable section

open Execution

/-- **Input.** The actual modulus and canonical base are borrowed at the stated
capacity. The source order divides the positive phase register's cardinality.

**Output.** The actual retained unsigned phase lies on the exact order grid.

**Resource budget.** The original sampler and paid decoder keep their native
counts and depths. The supplied words are included in resident storage and
the fixed circuit has an independent static size allowance.

**Success.** The real measured index lies on the exact grid with probability one.

**Source.** [dW19, qcnotes.tex:2243-2251]. -/
@[expose] public def problem (N x t width : Nat) :
    Problem (Sampling.Native.Framed.model t width)
      (Runtime.inputContext width) (Runtime.resultContext t width)
      (.unsignedWord t) where
  Witness := Witness N x t width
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
        (t + 5 * t.choose 2 + (if t / 2 = 0 then 0 else 3))) + t + 1 + 2 * t

/-- The literal capacity ledgers preserve the correctness of the very same stored-input run. -/
private lemma complete_correct (N x t width : Nat) :
    Algorithm.Solves (algorithm t width) (problem N x t width) := by
  have previous := Runtime.algorithm_solves N x t width
  refine
    { success := previous.success
      states := previous.states
      borrowed := previous.borrowed
      events := previous.events
      resident := ?_
      auxiliary := ?_
      time := previous.time
      codeSize := previous.codeSize }
  · intro environment witness reference input valid initialized path supported
    have bounded := previous.resident environment witness reference input valid initialized
      path supported
    exact bounded.trans_eq (residentAllowance_literal t width)
  · intro environment witness reference input valid initialized path supported
    have bounded := previous.auxiliary environment witness reference input valid initialized
      path supported
    exact bounded.trans_eq (auxiliaryAllowance_literal t width)

/-- Exact-grid correctness includes the declared oracle and the two actual source inputs. -/
@[entrypoint]
public theorem main (N x t width : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem N x t width) :=
  ⟨algorithm t width, complete_correct N x t width⟩

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint
