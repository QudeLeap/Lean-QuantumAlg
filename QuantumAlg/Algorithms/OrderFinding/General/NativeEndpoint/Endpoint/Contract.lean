/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Specification.Core
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Execution.Capacity
public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.LiteralSyntax
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.LiteralSyntax
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Depth
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Space
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Space
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # The literal original capacity-indexed order finding contract -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

open SourceRuntimeEndpoint (inputContext resultContext resultShape eventBudget)

/-- **Input.** The original modulus and canonical base are borrowed at the
stated capacity. The true order and the source width window govern admissibility.

**Output.** The retained optional order word equals the true order on success.

**Resource budget.** The same fixed execution pays for all runtime recovery,
including copies from the borrowed modulus. Event, space, time and syntax-size
limits depend on the supplied capacities.

**Success.** The actual output is correct with at least `totient(order) / (3 * order)`
probability. Both borrowed inputs and their correlations are restored.

**Source.** [Sho95, source.tex:1614-1633] [dW19, qcnotes.tex:2293-2301]. -/
@[expose] public def problem {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    Problem (.quantum AlgorithmGate.model (UnitarySource.model (t + width) false false false)
      BitWord.model .empty) (inputContext width) (resultContext t width) (resultShape t) :=
  { Witness := Nat
    valid := fun environment order state => orderAdmitted spec x t environment order state
    initialization := fun _ _ _ => True
    accepts := fun _ order _ output => output = .optionSome (CShape.wordOfNat (t + 1) order)
    successLB := fun _ order => SourceRuntimeEndpoint.successLB order
    states := fun _ _ => []
    resources :=
      { events := orderFindingEvents% t, width
        resident := SpacePool.ofCounts (kind := .quantum) [(.classicalBits,
          12 * t + 3 * width + 15 + Nat.max (t + 1) (8 * width + 2)),
          (.quantumSystems 2, t + width)]
        auxiliary := SpacePool.ofCounts (kind := .quantum) [(.classicalBits,
          12 * t + 2 * width + 15 + Nat.max (t + 1) (8 * width + 2)),
          (.quantumSystems 2, t + width)]
        codeSize := 22 * t * t + 122 * t + 44 * (t / 2) + 207 }
    quantumTimeLimit :=
      (if t + width = 0 then 0 else 1) +
        ((if t = 0 then 0 else 1) + 1 + (t + 5 * t.choose 2 + (if t / 2 = 0 then 0 else 3))) +
        t + 1 + (4 * (t + 1) + 4 + 2 * (t + 1) * (15 + 6 * (t + 1))) }

private lemma base_resident (width : Nat) :
    (SourceRuntimeEndpoint.baseContext width).residentSpace =
      SpacePool.ofShape (.canonicalResidue width) := by
  unfold SourceRuntimeEndpoint.baseContext ShorSourceJoint.pre
  rw [RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty, add_zero]

private lemma input_auxiliary (width : Nat) :
    (SourceRuntimeEndpoint.inputContext width).auxiliarySpace = 0 := by
  change ((ShorSourceJoint.SourceRuntimeEndpoint.baseContext width).addBorrowedInput
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusKey width) (.unsignedWord (width + 1))
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusFresh width)).auxiliarySpace = 0
  rw [RuntimeCtx.auxiliarySpace_addBorrowedInput]
  unfold ShorSourceJoint.SourceRuntimeEndpoint.baseContext ShorSourceJoint.pre
  rw [RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty]

private lemma event_budget_eq {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).resources.events =
      SourceRuntimeEndpoint.eventBudget t width := by
  ext event
  simp only [problem, SourceRuntimeEndpoint.eventBudget, Sampling.Native.eventBudget,
    Sampling.Native.unitaryBudget,
    ClassicalRoutines.OrderRecovery.Native.Runtime.eventEnvelope,
    ClassicalRoutines.OrderRecovery.Native.Runtime.visitEnvelope,
    ClassicalRoutines.OrderRecovery.Native.initializationEnvelope,
    ClassicalRoutines.OrderRecovery.Native.candidateEvents,
    ClassicalRoutines.OrderRecovery.Native.validationEvents,
    ClassicalRoutines.OrderRecovery.Native.selectionEnvelope,
    ClassicalRoutines.OrderRecovery.Native.rejectionEvents,
    ClassicalRoutines.OrderRecovery.Native.acceptanceEvents,
    ClassicalRoutines.Modular.NativePower.Runtime.eventEnvelope,
    ClassicalRoutines.Modular.NativePower.exponentEnvelope,
    ClassicalRoutines.Modular.NativePower.bitEnvelope,
    ClassicalRoutines.Modular.NativePower.multiplyEnvelope,
    ClassicalRoutines.ConstantWord.envelope, ClassicalRoutines.ConstantWord.bitEnvelope,
    ClassicalRoutines.ConstantWord.shiftEvent, ClassicalRoutines.ConstantWord.incrementEvent,
    ClassicalRoutines.TerminalDecode.envelope, ClassicalRoutines.TerminalDecode.bitEnvelope,
    ClassicalRoutines.TerminalDecode.shiftEvent, ClassicalRoutines.TerminalDecode.incrementEvent,
    ResourcePool.scale]
  all_goals rfl


private lemma resident_budget_eq {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).resources.resident = SourceRuntimeEndpoint.residentSpaceBudget t width := by
  change SpacePool.ofCounts _ = _
  rw [SourceRuntimeEndpoint.residentSpaceBudget, base_resident]
  ext axis
  cases axis <;> simp [SourceRuntimeEndpoint.spaceBudget, SourceRuntimeEndpoint.recoveryBits,
    Sampling.Native.spaceBudget, SpacePool.ofShape, SpacePool.spacePool_apply_ofCounts]
  all_goals omega

private lemma auxiliary_budget_eq {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).resources.auxiliary =
      SourceRuntimeEndpoint.spaceBudget t width + (inputContext width).auxiliarySpace := by
  change SpacePool.ofCounts _ = _
  rw [input_auxiliary, add_zero]
  ext axis
  cases axis <;> simp [SourceRuntimeEndpoint.spaceBudget, SourceRuntimeEndpoint.recoveryBits,
    Sampling.Native.spaceBudget, SpacePool.ofShape, SpacePool.spacePool_apply_ofCounts]
  all_goals omega

private lemma matching_resource_ledgers {model : ExecutionModel}
    (first second : ResourceBudget model)
    (events : first.events = second.events) (resident : first.resident = second.resident)
    (auxiliary : first.auxiliary = second.auxiliary) (size : first.codeSize = second.codeSize) :
    first = second := by
  cases first
  cases second
  cases events
  cases resident
  cases auxiliary
  cases size
  rfl

private lemma literal_time_eq {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).quantumTimeLimit = SourceRuntimeEndpoint.depthBudget t width := by
  rw [SourceRuntimeEndpoint.depthBudget, Sampling.Native.depthBudget]
  rfl

/-- Transport between the literal resource record and its proved execution ledger. -/
lemma literal_matches_runtime {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    problem spec x t = SourceRuntimeEndpoint.problem spec x t := by
  let model := Sampling.Native.Framed.model t width
  let target := problem spec x t
  let original := SourceRuntimeEndpoint.problem spec x t
  have fields : target =
      { original with
        resources := target.resources
        quantumTimeLimit := target.quantumTimeLimit } := rfl
  have ledger := @matching_resource_ledgers model target.resources original.resources
    (event_budget_eq spec x t) (resident_budget_eq spec x t) (auxiliary_budget_eq spec x t) rfl
  have time : target.quantumTimeLimit = original.quantumTimeLimit := literal_time_eq spec x t
  calc
    _ = { original with
          resources := target.resources
          quantumTimeLimit := target.quantumTimeLimit } := fields
    _ = original := by rw [ledger, time]

/-- The same borrowed-modulus runtime meets the independent capacity-indexed contract. -/
@[entrypoint] public theorem main {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    ∃ candidate : Algorithm
        (.quantum AlgorithmGate.model (UnitarySource.model (t + width) false false false)
          BitWord.model .empty) (inputContext width) (resultContext t width) (resultShape t) true,
      Algorithm.Solves candidate (problem spec x t) :=
  ⟨algorithm spec t, (congrArg (Algorithm.Solves (algorithm spec t))
    (literal_matches_runtime spec x t)).mpr (SourceRuntimeEndpoint.algorithm_solves spec x t)⟩

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
