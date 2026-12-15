/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Coordinates
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Size
import all QuantumAlg.Primitives.QFT.Source.Size

/-! # Arithmetic of the actual native capacity-Shor ledgers -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open ClassicalRoutines

noncomputable section

private lemma zero_quantum_time {model : ExecutionModel} (budget : ResourcePool model)
    (outside : ∀ event : Resource.Event model,
      (∀ label, Resource.Event.classicalOperation label ≠ event) →
        ResourcePool.count event budget = 0) :
    ResourcePool.weightedCount Resource.Event.quantumDuration budget = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  by_cases classicalEvent : ∃ label, event = .classicalOperation label
  · obtain ⟨label, rfl⟩ := classicalEvent
    rfl
  · have none : ∀ label, Resource.Event.classicalOperation label ≠ event :=
      fun label same => classicalEvent ⟨label, same.symm⟩
    have absent : event ∉ budget := Multiset.count_eq_zero.mp (outside event none)
    exact False.elim (absent present)

private lemma sampler_has_zero_quantum_time (width : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (Sampler.Capacity.drawBudget (model := CapacityQuery.model width) width) = 0 :=
  zero_quantum_time _ (sampler_nonclassical width)

private lemma recovery_has_zero_quantum_time (width : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration
      (CapacityRecovery.eventBudget (model := CapacityQuery.model width) width) = 0 :=
  zero_quantum_time _ (recovery_nonclassical width)

private lemma quantum_time_ledger (width count : Nat) :
    ResourcePool.weightedCount Resource.Event.quantumDuration (eventBudget width count) =
      count * (10 * width ^ 2 + 5 * width + 1) := by
  obtain ⟨cnot, single⟩ := native_gate_polynomials width
  have roundTime :
      ResourcePool.weightedCount Resource.Event.quantumDuration (CapacityRound.eventBudget width) =
        10 * width ^ 2 + 5 * width + 1 := by
    simp only [CapacityRound.eventBudget, CapacityRound.observationBudget,
      CapacityRound.resetBudget, CapacityRound.readoutBudget, CapacityRound.feedbackBudget,
      ResourcePool.weightedCount_add, sampler_has_zero_quantum_time, recovery_has_zero_quantum_time,
      DeclaredSource.eventEnvelope, ResourcePool.weightedCount_singleton,
      ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_ofList,
      FirstAccepted.Direct.copyTrace, Resource.Event.quantumDuration_classicalOperation,
      Resource.Event.quantumDuration_gate, Resource.Event.quantumDuration_oracle,
      Resource.Event.quantumDuration_measurement, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, zero_add, add_zero, mul_one, mul_zero]
    omega
  simp [eventBudget, CapacityLoop.eventBudget, initialBudget, CapacityLoop.terminalBudget,
    ResourcePool.scale, roundTime]

/-- The complete real path retains the source's conservative public time ceiling. -/
lemma runAtCount_quantumTime_le (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (width : Nat) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.quantumTime path ≤
      3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 := by
  have upper := runAtCount_depth_le base noQuantum width positive modulus count
    Resource.Event.quantumDuration path
  rw [quantum_time_ledger] at upper
  apply upper.trans
  have round : 10 * width ^ 2 + 5 * width + 1 ≤ 66 * width ^ 2 + 232 * width + 317 := by omega
  exact (Nat.mul_le_mul_left count round).trans (by omega)

/-- Pure arithmetic of the static constructor formula used in the public Shor problem. -/
lemma codeSizeLimit_literal (width count : Nat) :
    codeSizeLimit width count = 17 + count * (92 * width ^ 2 + 475 * width + 900) := by
  have divide : 2 * width / 2 = width := by omega
  simp only [codeSizeLimit, attemptSize, observationSize, Sampler.Capacity.drawCodeSize,
    Sampler.Capacity.maskSize, querySize, QuantumFourierTransform.Native.inverseCodeSize,
    QuantumFourierTransform.Source.codeSize, CapacityRecovery.codeSize,
    OrderRecovery.Native.Runtime.codeSize, Modular.NativePower.Runtime.codeSize, divide]
  ring

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
