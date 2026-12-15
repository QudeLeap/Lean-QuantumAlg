/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Core.Execution.Preparation

/-! # Opening the DLP bank charges one native preparation per physical wire -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

/-- The actual allocation prepares only the independently fixed number of qubits. -/
lemma prepareBank_pool_exact (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (path : (prepareBank geometry G).Path) :
    (prepareBank geometry G).resourcePool path =
      ResourcePool.singleton (.preparation (model := geometry.model G) (2 : ℕ+))
        geometry.qubitCount := by
  let gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)
  let services := ClassicalFiniteGroupOracle.model G
  let event : Resource.Event (geometry.model G) := .preparation (2 : ℕ+)
  change ResourcePool.ofList
    (ZeroPreparation.eventTrace gates geometry.oracleModel geometry.layout BitWord.model
      services) = ResourcePool.singleton event geometry.qubitCount
  have prepared : (fun wire : Fin geometry.qubitCount =>
      (Resource.Event.preparation (model := geometry.model G)
        (geometry.layout.wire wire).dimension)) = fun _ => event :=
    funext fun wire => congrArg (Resource.Event.preparation (model := geometry.model G))
      (geometryQubit geometry wire)
  unfold ZeroPreparation.eventTrace
  change ResourcePool.ofList (List.ofFn (fun wire : Fin geometry.qubitCount =>
    Resource.Event.preparation (model := geometry.model G) (geometry.layout.wire wire).dimension))
      = _
  rw [prepared, List.ofFn_const]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
