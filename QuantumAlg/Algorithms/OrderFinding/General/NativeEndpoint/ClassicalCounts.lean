/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint
public import QuantumAlg.Util.Order.Finding
public import QuantumAlg.Algorithms.OrderFinding.Oracle
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint.Contract
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.Depth.WeightedCost

/-!
# Classical-operation count of complete native general order finding

The source sampler packs one phase word. The finite recovery allowance counts
decoding, loading, candidate visits, modular validation and result packing.
The independent budget bounds every actual path, including failed samples.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

private lemma sampling_classicalCount (t width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (Sampling.Native.eventBudget t width) = 1 := by
  simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget,
    Resource.Event.classicalOperationWeight]

private lemma eventBudget_classicalCount (t width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (SourceRuntimeEndpoint.eventBudget t width) =
      4 * (t + 1) + 5 +
        2 * (t + 1) * (17 + 6 * (t + 1)) := by
  rw [SourceRuntimeEndpoint.eventBudget, ResourcePool.weightedCount_add, sampling_classicalCount,
    ClassicalRoutines.OrderRecovery.Native.Runtime.eventEnvelope_classicalCount]
  omega

/-- The problem's independent event allowance has an explicit classical weight. -/
public lemma generalOrderFinding_problem_classicalOperations {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (problem spec x t).resources.events =
      4 * (t + 1) + 5 +
        2 * (t + 1) * (17 + 6 * (t + 1)) := by
  rw [literal_matches_runtime]
  exact eventBudget_classicalCount t width

/-- Every path of the same public algorithm fits the classical-operation allowance. -/
public lemma generalOrderFinding_algorithm_classicalOperations_le {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm spec t).run.code.resourcePool path) ≤
      4 * (t + 1) + 5 +
        2 * (t + 1) * (17 + 6 * (t + 1)) := by
  have bounded := ResourcePool.weightedCount_mono
    Resource.Event.classicalOperationWeight (SourceRuntimeEndpoint.code_events_le t width path)
  exact bounded.trans_eq (eventBudget_classicalCount t width)

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
