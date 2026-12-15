/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Core.Execution.Trace

/-! # Exact physical event coordinates of the complete general order program -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

noncomputable section

open ClassicalRoutines

attribute [local irreducible] Circuit.pathFintype

private lemma recovery_envelope_count_nonclassical {model : ExecutionModel}
    [BitWord.Selected model] (width t : Nat) (event : Resource.Event model)
    (nonclassical : ∀ operation, Resource.Event.classicalOperation operation ≠ event) :
    ResourcePool.count event (OrderRecovery.Native.Runtime.eventEnvelope model width t) = 0 := by
  simp [OrderRecovery.Native.Runtime.eventEnvelope, OrderRecovery.Native.Runtime.visitEnvelope,
    OrderRecovery.Native.initializationEnvelope, OrderRecovery.Native.selectionEnvelope,
    OrderRecovery.Native.candidateEvents, OrderRecovery.Native.validationEvents,
    OrderRecovery.Native.rejectionEvents, OrderRecovery.Native.acceptanceEvents,
    TerminalDecode.envelope, TerminalDecode.bitEnvelope, TerminalDecode.shiftEvent,
    TerminalDecode.incrementEvent, ConstantWord.envelope, ConstantWord.bitEnvelope,
    ConstantWord.shiftEvent, ConstantWord.incrementEvent, Modular.NativePower.Runtime.eventEnvelope,
    Modular.NativePower.exponentEnvelope, Modular.NativePower.bitEnvelope,
    Modular.NativePower.multiplyEnvelope, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    nonclassical]

private lemma recovery_count_nonclassical (t width : Nat) (path : (recoveryCode t width).Path)
    (event : Resource.Event (Sampling.Native.Framed.model t width))
    (nonclassical : ∀ operation, Resource.Event.classicalOperation operation ≠ event) :
    ResourcePool.count event ((recoveryCode t width).resourcePool path) = 0 := by
  have permitted : (recoveryCode t width).resourcePool path ≤
      OrderRecovery.Native.Runtime.eventEnvelope (Sampling.Native.Framed.model t width) width t :=
    OrderRecovery.Native.Runtime.nativeRecovery_into_pool_le
      (model := Sampling.Native.Framed.model t width) (modulusWidth := width) (phaseBits := t)
      (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width) path
  have bound := ResourcePool.le_iff_count.mp permitted event
  rw [recovery_envelope_count_nonclassical width t event nonclassical] at bound
  exact Nat.eq_zero_of_le_zero bound

/-- The actual recovery adds no physical gate, preparation, measurement or oracle query. -/
lemma code_count_nonclassical (t width : Nat) (path : (code t width).Path)
    (event : Resource.Event (Sampling.Native.Framed.model t width))
    (nonclassical : ∀ operation, Resource.Event.classicalOperation operation ≠ event) :
    ResourcePool.count event ((code t width).resourcePool path) =
      ResourcePool.count event (Sampling.Native.eventBudget t width) := by
  unfold code at path ⊢
  rw [sequence_events, recoveryStage_events, ResourcePool.count_add]
  have sampled : (samplingCode t width).resourcePool path.1 = Sampling.Native.eventBudget t width :=
    Sampling.Native.Framed.code_events (pre width) (pre_quantumWires width) t width path.1
  rw [sampled, recovery_count_nonclassical t width path.2.2 event nonclassical, Nat.add_zero]

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
