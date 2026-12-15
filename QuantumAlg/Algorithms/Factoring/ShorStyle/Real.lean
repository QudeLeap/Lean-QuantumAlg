/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.State
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.Execution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.State
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Model
public import QuantumAlg.Core.Algorithm.Solves
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.Execution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar

/-! # Complete Shor factoring on a borrowed stored modulus -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget

open Canonical Canonical.DeclaredSource.Runtime

noncomputable section

/-- **Input.** One borrowed unsigned modulus at public capacity `width + 1`, a
positive failure target `η`, and the declared ordinary modular-exponentiation
service. The unknown factors enter only the legal-input and acceptance predicates.

**Output.** An optional declared prime factor. Every outcome retains the
complete prepared bank at zero, jointly with the original external reference.

**Resource budget.** The physical bank uses `3 * width` qubits. The direct
logarithmic count at source floor `1 / (48 * width)` scales explicit per-round
native event and static constructor allowances. Storage retains all original
sample, parameter and readout cells together with the simultaneously live scratch.

**Success.** The implementation returns a declared prime factor with
probability at least `1 - η`. A target at least one runs the actual original
initialization and empty terminal pack.

**Source.** [Sho95, source.tex:1124-1169,1183-1245];
[dW19, qcnotes.tex:2203-2225].
-/
@[expose] public def problem (width : Nat) (η : Real) (_positive : 0 < width)
    (targetPositive : 0 < η) :
    Problem (.quantum AlgorithmGate.model (Canonical.DeclaredSource.model width (2 * width))
      BitWord.model .empty) (CapacityInput.pre width) (CapacityInput.finalContext width η)
      (.option (.unsignedWord width)) :=
  let count := ⌈Real.log η / Real.log (1 - 1 / (48 * (width : Real)) : Real)⌉₊
  { Witness := CapacityInput.Witness width
    valid := CapacityInput.valid
    initialization := fun _ _ _ => True
    accepts := fun _ witness _ result => CapacityInput.accepts witness result
    successLB := fun _ _ => ⟨ENNReal.ofReal (1 - η), by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    states := fun _ _ => [CapacityInput.stateRequirement width η]
    resources :=
      { events :=
        let model := ExecutionModel.quantum AlgorithmGate.model
          (Canonical.DeclaredSource.model width (2 * width)) BitWord.model .empty
        let classical (label : Resource.ClassicalOpLabel) :=
          Resource.Event.classicalOperation (model := model) label
        let charge (label : Resource.ClassicalOpLabel) :=
          ResourcePool.singleton (model := model) (classical label)
        let events (values : List (Resource.Event model)) :=
          ResourcePool.ofList (model := model) values
        let inputWidth := width + 1
        let orderWidth := 2 * width + 1
        let inputLiteral := ResourcePool.scale inputWidth
          (charge (.wordUnary .shiftLeft inputWidth) +
            charge (.wordUnary .increment inputWidth))
        let orderLiteral := ResourcePool.scale orderWidth
          (charge (.wordUnary .shiftLeft orderWidth) +
            charge (.wordUnary .increment orderWidth))
        let inputCopy := charge (.wordUnary .copy inputWidth)
        let widthCopy := charge (.wordUnary .copy width)
        let gcd := events
          [classical (.wordUnary .copy inputWidth),
            classical (.wordUnary .copy inputWidth),
            classical (.wordBinary .equal inputWidth), classical (.bit .not)] +
          (ResourcePool.scale (2 * inputWidth + 1) (events
            [classical (.divRem inputWidth inputWidth),
              classical (.wordUnary .copy inputWidth),
              classical (.wordUnary .copy inputWidth),
              classical (.wordBinary .equal inputWidth),
              classical (.bit .not)]) + inputCopy)
        let mask := (inputLiteral + ResourcePool.scale inputWidth
          (inputLiteral + (charge (.wordBinary .lessThan inputWidth) +
            charge (.wordUnary .increment inputWidth)))) +
          events [classical (.wordUnary .copy inputWidth),
            classical (.wordBinary .bitXor width)] +
          ResourcePool.scale width (charge (.wordBinary .lessThan inputWidth) +
            events [classical (.wordUnary .shiftLeft width),
              classical (.wordUnary .increment width),
              classical (.wordUnary .decrement inputWidth)])
        let decode := ResourcePool.scale width
          (charge (.wordUnary .shiftLeft width) +
            charge (.wordUnary .increment width))
        let selector :=
          events [classical (.bit .not),
            classical (.bit .and)] +
          events [classical (.wordUnary .copy width),
            classical (.bit .copy)]
        let slot := decode +
          (charge (.wordBinary .bitAnd width) +
            events [classical (.wordResize width inputWidth),
              classical (.wordBinary .lessThan inputWidth),
              classical (.wordBinary .lessThan inputWidth),
              classical (.bit .and)]) + selector
        let decision := events
          [classical (.wordUnary .copy width),
            classical (.wordBinary .bitXor width),
            classical (.wordUnary .increment width), classical (.bit .xor)] +
          ((charge (.wordResize width inputWidth) +
            (gcd + (events [classical (.wordResize width inputWidth),
              classical (.wordBinary .equal inputWidth)] +
              (events [classical (.wordUnary .copy width),
                classical (.wordBinary .bitXor width)] +
                events [classical (.wordResize inputWidth width),
                  classical (.bit .not)])))) +
            charge (.nominalEncoding (.packProduct width (1 + width))))
        let sampler := charge (.randomBits (16 * width)) +
          (mask + (inputCopy + (ResourcePool.scale 16 slot + decision)))
        let multiply := charge (.mulFull width width) +
          charge (.divRem (width + width) inputWidth) +
          charge (.wordResize inputWidth width)
        let power := charge (.residueEncoding .unpack width) +
          (inputCopy + (charge (.wordUnary .increment width) +
            (ResourcePool.scale orderWidth (multiply + multiply) + widthCopy)))
        let selection := ResourcePool.max (events
          [classical (.wordUnary .copy orderWidth),
            classical (.wordUnary .copy orderWidth),
            classical (.wordUnary .copy orderWidth),
            classical (.wordUnary .copy orderWidth),
            classical (.wordBinary .lessThan orderWidth)])
          (events [classical (.wordUnary .copy orderWidth),
            classical (.bit .copy), classical (.bit .not)])
        let orderInitial := orderLiteral + (orderLiteral + events
          [classical (.wordUnary .increment orderWidth),
            classical (.wordUnary .increment width), classical (.bit .not)])
        let orderVisit := events
          [classical (.divRem orderWidth orderWidth),
            classical (.wordBinary .mulLow orderWidth),
            classical (.wordBinary .add orderWidth)] +
          ((power + events [classical (.wordBinary .lessThan orderWidth),
            classical (.wordBinary .equal width), classical (.bit .and)]) +
            selection)
        let orderPrefix := charge (.residueEncoding .pack width) +
          ((orderInitial + (ResourcePool.scale (2 * orderWidth) orderVisit +
            charge (.nominalEncoding (.packOption orderWidth)))) +
            charge (.nominalEncoding (.unpackOption orderWidth)))
        let optionResult := charge (.nominalEncoding (.packOption width))
        let verified := events
          [classical (.wordBinary .lessThan inputWidth),
            classical (.wordBinary .lessThan inputWidth),
            classical (.bit .and)] +
          (charge (.divRem inputWidth inputWidth) +
            charge (.wordBinary .equal inputWidth))
        let packVerified := charge (.wordResize inputWidth width) + optionResult
        let verifyAndPack := verified + packVerified
        let clear := charge (.wordBinary .bitXor inputWidth)
        let predecessor := (charge (.wordResize width inputWidth) +
          (charge (.wordUnary .decrement inputWidth) +
            clear)) + (clear + gcd)
        let successor := (charge (.wordResize width inputWidth) +
          (charge (.wordUnary .increment inputWidth) +
            0)) + (clear + gcd)
        let factor := predecessor + (verified + ResourcePool.max packVerified
          (successor + verifyAndPack))
        let halfOrder := (charge (.wordUnary .shiftRight orderWidth) + power) + factor
        let guard := charge (.wordBinary .bitXor orderWidth) +
          (charge (.bit .not) +
            (charge (.wordBinary .lessThan orderWidth) +
              (charge (.bit .and) +
                charge (.bit .and))))
        let reject := charge (.bit .xor) +
          optionResult
        let early := charge (.wordResize width inputWidth) + verifyAndPack
        let odd := ResourcePool.max early
          (orderPrefix + (guard + ResourcePool.max halfOrder reject))
        let recovery := clear + (inputLiteral + ResourcePool.max odd (inputLiteral + verifyAndPack))
        let query := ResourcePool.singleton (model := model)
          (.gate AlgorithmGate.Coordinate.singleQubit)
          (2 * (2 * width) + 3 * (2 * width).choose 2) +
          ResourcePool.singleton (model := model) (.gate AlgorithmGate.Coordinate.cnot)
            (2 * (2 * width).choose 2 + 3 * ((2 * width) / 2)) +
          ResourcePool.singleton (model := model)
            (.oracle Canonical.DeclaredSource.Coordinate.modularExponentiation)
        let readout := (2 * width) • ResourcePool.singleton (model := model)
          (.measurement (2 : ℕ+)) +
          charge (.nominalEncoding (.packFiniteBits (2 * width)))
        let reset := (3 * width) • ResourcePool.singleton (model := model) (.measurement (2 : ℕ+)) +
          (3 * width) • ResourcePool.singleton (model := model)
            (.gate AlgorithmGate.Coordinate.singleQubit)
        let feedback := charge (.nominalEncoding (.unpackOption width)) +
          events [classical (.wordUnary .copy width),
            classical (.bit .copy)]
        let initial := charge (.bit .xor) +
          (3 * width) • ResourcePool.singleton (model := model) (.preparation (2 : ℕ+))
        initial + (ResourcePool.scale count
          (((sampler + (query + readout)) + recovery + reset) + feedback) + optionResult)
        resident := SpacePool.ofCounts (kind := .quantum)
          [(.quantumSystems 2, 3 * width),
            (.classicalBits, count * (22 * width + 1) + 70 * width + 42)]
        auxiliary := SpacePool.ofCounts (kind := .quantum)
          [(.quantumSystems 2, 3 * width),
            (.classicalBits, count * (22 * width + 1) + 70 * width + 42)]
        codeSize := 17 + count * (92 * width ^ 2 + 475 * width + 900) }
    quantumTimeLimit := 3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 }

private lemma literal_events (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    (problem width η positive targetPositive).resources.events =
      CapacityMachine.eventBudget width (CapacityCalibration.shorCount width η) := by
  simp only [problem, CapacityMachine.eventBudget, CapacityLoop.eventBudget,
    CapacityRound.eventBudget, CapacityRound.observationBudget, Sampler.Capacity.drawBudget,
    Sampler.Capacity.prepareBudget, Sampler.Decision.nativeEnvelope,
    Sampler.Decision.acceptedEnvelope, CapacityRecovery.eventBudget, CapacityRecovery.oddBudget,
    CapacityRecovery.earlyBudget, CapacityRecovery.evenBudget, CapacityRecovery.halfBudget,
    CapacityRecovery.selectionBudget, CapacityRecovery.adjacentBudget,
    ClassicalRoutines.NumberTheory.GCD.nativeEnvelope,
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]
  all_goals rfl

/-- All public fields constrain the same actual capacity run. -/
private lemma complete_correct (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    (algorithm width positive η).Solves
      (problem width η positive targetPositive) := by
  constructor
  · intro environment witness _ original legal _admitted
    exact CapacityInput.run_success width positive η targetPositive environment witness
      original legal
  · intro environment witness _ original legal _admitted requirement present
    have same : requirement = CapacityInput.stateRequirement width η :=
      List.mem_singleton.mp present
    subst requirement
    exact CapacityInput.stateRequirement_holds width positive η environment witness original legal
  · intro environment _ _ original _legal _admitted
    exact CapacityInput.run_restores width positive η environment original
  · intro _ _ _ _ _legal _admitted path _supported
    rw [literal_events]
    exact CapacityMachine.runAtCount_pool_le (CapacityInput.pre width)
      (CapacityInput.noQuantum width) width positive (CapacityInput.modulusRef width)
      (CapacityCalibration.shorCount width η) path
  · intro _ _ _ _ _legal _admitted path _supported
    exact CapacityInput.path_resident_le width positive η path
  · intro _ _ _ _ _legal _admitted path _supported
    exact CapacityInput.path_auxiliary_le width positive η path
  · intro _ _ _ _ _legal _admitted path _supported
    exact CapacityMachine.runAtCount_quantumTime_le (CapacityInput.pre width)
      (CapacityInput.noQuantum width) width positive (CapacityInput.modulusRef width)
      (CapacityCalibration.shorCount width η) path
  · have proven := CapacityMachine.run_codeSize_le (CapacityInput.pre width)
      (CapacityInput.noQuantum width) width positive (CapacityInput.modulusRef width) η
    rw [CapacityMachine.codeSizeLimit_literal] at proven
    exact proven

/-- The paid stored-input Shor algorithm solves the literal real-target problem. -/
@[entrypoint precision:=[η]]
public theorem main (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem width η positive targetPositive) :=
  ⟨algorithm width positive η, complete_correct width η positive targetPositive⟩

end

end QuantumAlg.Factoring.ShorStyle.RealTarget
