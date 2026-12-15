/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Record
import all QuantumAlg.Core.Execution.Quantum.Gate.Instruction
import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView

/-! # Count and time of each actual native rotation arm at its original placement -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {control target : Fin ctx.systemCount}
    (q : (ctx.quantumLayout.wire target).dimension = 2)
    (one : CInputRef ctx (.unsignedWord 1)) (denominator : CInputRef ctx (.unsignedWord width))

private abbrev RotationModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model

local notation "fullRotation" => rotation (oracles := oracles) (operations := BitWord.model)
  (services := ClassicalOracleModel.empty) (allowAllocation := false) one denominator 0 target q

/-- The selected denominator changes the full native gate angle and retains one actual event. -/
lemma fullRotation_ledger (path : (fullRotation).Path) :
    ResourcePool.count (.gate (model := RotationModel width oracles) .singleQubit)
        ((fullRotation).resourcePool path) = 1 ∧
    ResourcePool.count (.gate (model := RotationModel width oracles) .cnot)
        ((fullRotation).resourcePool path) = 0 ∧
    (fullRotation).quantumTime path = 1 := by
  have trace : (fullRotation).eventTrace path = [.gate .singleQubit] := rfl
  have events : (fullRotation).resourcePool path =
      ResourcePool.singleton (model := RotationModel width oracles) (.gate .singleQubit) := by
    unfold Circuit.resourcePool
    rw [trace]
    rfl
  refine ⟨?_, ?_, rfl⟩
  · rw [events, ResourcePool.count_singleton_self]
  · rw [events]
    exact ResourcePool.count_singleton_of_ne (by simp) 1

variable (physical : OpenRotationPlacement control target one denominator)

local notation "controlled" => placedOpenRotation (oracles := oracles) physical

/-- The actual placed operand gate sequence retains the four one-qubit gates, two CNOTs
and five serial dependency layers of the original open-control word. -/
lemma placedOpenRotation_ledger (path : (controlled).Path) :
    ResourcePool.count (.gate (model := RotationModel width oracles) .singleQubit)
        ((controlled).resourcePool path) = 4 ∧
    ResourcePool.count (.gate (model := RotationModel width oracles) .cnot)
        ((controlled).resourcePool path) = 2 ∧
    (controlled).quantumTime path = 5 := by
  let body := openRotation (oracles := oracles) (operations := BitWord.model)
    physical.separate physical.localOne physical.localDenominator
    physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit
  have trace : (controlled).eventTrace path =
      [.gate .singleQubit, .gate .singleQubit, .gate .cnot, .gate .singleQubit, .gate .cnot,
        .gate .singleQubit] :=
    openRotation_eventTrace (oracles := oracles) (operations := BitWord.model)
      physical.separate physical.localOne physical.localDenominator
        physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit path
  have nativeTime : (controlled).quantumTime path = 5 := by
    change Circuit.quantumTime (.ownedLayoutView physical.view (.embed physical.placement body))
      path = _
    exact (Circuit.quantumTime_ownedLayoutView physical.view (.embed physical.placement body)
      path).trans ((Circuit.quantumTime_embed physical.placement body path).trans
        (openRotation_quantumTime (oracles := oracles) (operations := BitWord.model)
          physical.separate physical.localOne physical.localDenominator
        physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit path))
  refine ⟨?_, ?_, nativeTime⟩
  · unfold Circuit.resourcePool
    rw [trace, ResourcePool.count_ofList]
    simp
  · unfold Circuit.resourcePool
    rw [trace, ResourcePool.count_ofList]
    simp

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
