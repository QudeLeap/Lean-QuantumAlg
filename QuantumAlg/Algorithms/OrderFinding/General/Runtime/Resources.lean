/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Resources
public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Depth
public import QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
public import QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Resources
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Depth
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Depth
import all QuantumAlg.Core.Execution.Trace

/-!
# Actual event and depth bounds of the runtime general-order program

The original source sampler and actual runtime recovery share one complete
execution path. Every real modulus copy is charged inside runtime power;
the retained option changes live storage but emits no event. Independent
budgets use only declared dimensions and preserve the original source costs.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

noncomputable section

/-- Independent coordinates for the unchanged source sample and complete runtime recovery. -/
public def eventBudget (t width : Nat) : ResourcePool (Sampling.Native.Framed.model t width) :=
  Sampling.Native.eventBudget t width +
    ClassicalRoutines.OrderRecovery.Native.Runtime.eventEnvelope
      (Sampling.Native.Framed.model t width) width t

/-- Independent serial duration, including real recovery initialization and terminal packing. -/
public def depthBudget (t width : Nat) : Nat :=
  Sampling.Native.depthBudget t width +
    (4 * (t + 1) + 4 + 2 * (t + 1) * (15 + 6 * (t + 1)))

private lemma sequence_events {model : ExecutionModel} {allowAllocation : Bool}
    {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid allowAllocation)
    (second : Circuit model mid post allowAllocation) (path : (first.seq second).Path) :
    (first.seq second).resourcePool path =
      first.resourcePool path.1 + second.resourcePool path.2 :=
  ResourcePool.ofList_append (first.eventTrace path.1) (second.eventTrace path.2)

private lemma sequence_depth {model : ExecutionModel} {allowAllocation : Bool}
    {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid allowAllocation)
    (second : Circuit model mid post allowAllocation)
    (duration : Resource.Event model → Nat) (path : (first.seq second).Path) :
    (first.seq second).depth duration path =
      first.depth duration path.1 + second.depth duration path.2 :=
  Circuit.depth_seq first second duration path.1 path.2

private lemma recoveryStage_events (t width : Nat) (path : (recoveryStage t width).Path) :
    (recoveryStage t width).resourcePool path = (recoveryCode t width).resourcePool path.2 := by
  unfold recoveryStage at path ⊢
  rw [sequence_events]
  exact zero_add _

private lemma recoveryStage_depth (t width : Nat) (path : (recoveryStage t width).Path) :
    (recoveryStage t width).depth (fun _ => 1) path =
      (recoveryCode t width).depth (fun _ => 1) path.2 := by
  unfold recoveryStage at path ⊢
  rw [sequence_depth]
  exact Nat.zero_add _

/-- Every complete actual execution fits the independent full event-coordinate pool. -/
lemma code_events_le (t width : Nat) (path : (code t width).Path) :
    (code t width).resourcePool path ≤ eventBudget t width := by
  unfold code at path ⊢
  rw [sequence_events, recoveryStage_events]
  have sampled := Sampling.Native.Framed.code_events
    (pre width) (pre_quantumWires width) t width path.1
  change (samplingCode t width).resourcePool path.1 = Sampling.Native.eventBudget t width
    at sampled
  rw [sampled]
  exact add_le_add le_rfl
    (ClassicalRoutines.OrderRecovery.Native.Runtime.nativeRecovery_into_pool_le
      (model := Sampling.Native.Framed.model t width)
      (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)
      path.2.2)

/-- Actual sequential depth includes the full source sample and its dependent recovery. -/
lemma code_depth_le (t width : Nat) (path : (code t width).Path) :
    (code t width).depth (fun _ => 1) path ≤ depthBudget t width := by
  unfold code at path ⊢
  rw [sequence_depth, recoveryStage_depth]
  have sampled := Sampling.Native.Framed.code_depth
    (pre width) (pre_quantumWires width) t width path.1
  change (samplingCode t width).depth (fun _ => 1) path.1 = Sampling.Native.depthBudget t width
    at sampled
  rw [sampled]
  exact Nat.add_le_add_left
    (ClassicalRoutines.OrderRecovery.Native.Runtime.nativeRecovery_into_unitDepth_le
      (model := Sampling.Native.Framed.model t width)
      (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)
      path.2.2) _

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
