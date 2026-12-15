/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Retained
import all QuantumAlg.Core.Execution.Trace

/-! # Exact native coordinates of the same stored-input source and decoder -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
noncomputable section
open ShorSourceJoint.SourceRuntimeEndpoint (pre pre_quantumWires)

/-- Actual decoding adds no event outside its classical-operation coordinates. -/
private lemma decoder_count_nonclassical (t width : Nat) (path : (decoder t width).Path)
    (event : Resource.Event (Sampling.Native.Framed.model t width))
    (nonclassical : ∀ operation, Resource.Event.classicalOperation operation ≠ event) :
    ResourcePool.count event ((decoder t width).resourcePool path) = 0 := by
  have bound := ResourcePool.le_iff_count.mp
    (ClassicalRoutines.TerminalDecode.terminalDecode_routine_pool_le
      (model := Sampling.Native.Framed.model t width) (samplePost t width) t .bigEndian
      (sampleRef t width) (resultKey t width) (resultFresh t width) path) event
  have zero : ResourcePool.count event
      (ClassicalRoutines.TerminalDecode.envelope
        (model := Sampling.Native.Framed.model t width) t) = 0 := by
    simp [ClassicalRoutines.TerminalDecode.envelope, ClassicalRoutines.TerminalDecode.bitEnvelope,
      ClassicalRoutines.TerminalDecode.shiftEvent, ClassicalRoutines.TerminalDecode.incrementEvent,
      nonclassical]
  rw [zero] at bound
  exact Nat.eq_zero_of_le_zero bound

/-- Every nonclassical coordinate is inherited exactly from the same source sample. -/
lemma code_count_nonclassical (t width : Nat) (path : (run t width).code.Path)
    (event : Resource.Event (Sampling.Native.Framed.model t width))
    (nonclassical : ∀ operation, Resource.Event.classicalOperation operation ≠ event) :
    ResourcePool.count event ((run t width).code.resourcePool path) =
      ResourcePool.count event (Sampling.Native.eventBudget t width) := by
  change ResourcePool.count event (ResourcePool.ofList
    ((sampleRun t width).code.eventTrace path.1 ++ (decoder t width).eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.count_add]
  change ResourcePool.count event ((sampleRun t width).code.resourcePool path.1) +
    ResourcePool.count event ((decoder t width).resourcePool path.2) = _
  rw [decoder_count_nonclassical t width path.2 event nonclassical, Nat.add_zero]
  have sampled : (sampleRun t width).code.resourcePool path.1 =
      Sampling.Native.eventBudget t width :=
    Sampling.Native.Framed.code_events (pre width) (pre_quantumWires width) t width path.1
  rw [sampled]

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
