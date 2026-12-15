/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Execution
public import QuantumAlg.Core.Algorithm.Solves
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.State
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.BorrowedGuarantees
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CapacitySpace
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.ScalarLedger
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Uniform.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Execution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Resources

/-! # Stored-modulus Shor with the original positive rational retry calibration -/

namespace QuantumAlg.Factoring.ShorStyle

open Execution Canonical Canonical.DeclaredSource.Runtime
open RealTarget (executionModel)
open Rational (algorithm post validInput repetitionCount legal_width
  borrowed_run_success targetStateRequirement_holds borrowed_run_restores
  outputStateRequirement atTargetRun targetCount runAtCount_pool_le
  path_resident_le path_auxiliary_le
  runAtCount_unitDepth_common_le runAtCount_codeSize_le)

noncomputable section

/-- Shor factoring with a positive retry count.

**Input.**
- A borrowed product $N$ of two distinct unknown primes, its width
  $w=\lceil\log_2 N\rceil$, the modular exponentiation oracle for $N$
  and a positive real failure target $\eta$.
**Output.**
- An optional prime factor. Each output leaves the bank at zero with the
  incoming reference and preserves the borrowed modulus.
**Resource budget.**
- For $k=\max\{1,\lceil\log\eta/\log(1-1/(48w))\rceil\}$ the program
  uses at most $k$ queries and $3w$ qubits. Each storage role allows
  $k(22w+1)+70w+42$ classical bits.
- The quantum time bound is $3w+k(66w^2+232w+317)+2$. Sampling, recovery,
  verification, resets and packing are charged. Both stored parity branches
  fit within $17+k(92w^2+487w+962)$ circuit nodes.
**Success.**
- The probability of returning a prime factor is at least $1-\eta$.
  The program still runs one round when $\eta\ge1$.
**Source.**
- [Sho95, source.tex:1124-1169,1183-1245] gives the factoring reduction.
  [dW19, qcnotes.tex:2203-2225] describes the modular exponentiation query.
-/
@[expose] public def problem (width : Nat) (η : Real) (_positive : 0 < width)
    (targetPositive : 0 < η) :
    Problem (executionModel width) (RealTarget.CapacityInput.pre width) (post width η)
      (.option (.unsignedWord width)) :=
  let count := Nat.max 1 ⌈Real.log η / Real.log (1 - 1 / (48 * (width : Real)) : Real)⌉₊
  { Witness := RealTarget.CapacityInput.Witness width
    valid := validInput
    initialization := fun _ _ _ => True
    accepts := fun _ witness _ output => RealTarget.CapacityInput.accepts witness output
    successLB := fun _ _ => ⟨ENNReal.ofReal (1 - η), by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    states := fun _ _ => [outputStateRequirement width η]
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
        codeSize := 17 + count * (92 * width ^ 2 + 487 * width + 962) }
    quantumTimeLimit := 3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 }

private lemma literal_events (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    (problem width η positive targetPositive).resources.events =
      CapacityMachine.eventBudget width (targetCount width η) := by
  simp only [problem, CapacityMachine.eventBudget, CapacityLoop.eventBudget,
    CapacityRound.eventBudget, CapacityRound.observationBudget, Sampler.Capacity.drawBudget,
    Sampler.Capacity.prepareBudget, Sampler.Decision.nativeEnvelope,
    Sampler.Decision.acceptedEnvelope, CapacityRecovery.eventBudget, CapacityRecovery.oddBudget,
    CapacityRecovery.earlyBudget, CapacityRecovery.evenBudget, CapacityRecovery.halfBudget,
    CapacityRecovery.selectionBudget, CapacityRecovery.adjacentBudget,
    ClassicalRoutines.NumberTheory.GCD.nativeEnvelope,
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]
  all_goals rfl

/-- The independent problem and every obligation refer to the same complete run. -/
private lemma algorithm_solves (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    (algorithm width positive η).Solves (problem width η positive targetPositive) := by
  constructor
  · intro environment witness _ original legal _
    exact borrowed_run_success width positive η targetPositive environment witness original legal.2
  · intro environment witness _ original legal _ requirement present
    have same : requirement = outputStateRequirement width η := List.mem_singleton.mp present
    subst requirement
    exact targetStateRequirement_holds width positive η environment witness original legal.2
  · intro environment _ _ original _ _
    exact borrowed_run_restores width positive η environment original
  · intro _ _ _ _ _ _ path _
    change (atTargetRun width positive η).code.resourcePool path ≤
      (problem width η positive targetPositive).resources.events
    rw [literal_events width η positive targetPositive]
    exact runAtCount_pool_le (RealTarget.CapacityInput.pre width)
      (RealTarget.CapacityInput.noQuantum width)
      width positive (RealTarget.CapacityInput.modulusRef width) (targetCount width η) path
  · intro _ _ _ _ _ _ path _
    exact path_resident_le width positive (targetCount width η) path
  · intro _ _ _ _ _ _ path _
    exact path_auxiliary_le width positive (targetCount width η) path
  · intro _ _ _ _ legal _ path _
    exact (Circuit.quantumTime_le_unitDepth _ _).trans
      (runAtCount_unitDepth_common_le (RealTarget.CapacityInput.pre width)
        (RealTarget.CapacityInput.noQuantum width)
        width positive (legal_width legal.1) (RealTarget.CapacityInput.modulusRef width)
        (targetCount width η) path)
  · exact runAtCount_codeSize_le (RealTarget.CapacityInput.pre width)
      (RealTarget.CapacityInput.noQuantum width)
      width positive (RealTarget.CapacityInput.modulusRef width) (targetCount width η)

/-- The complete positive-count endpoint for a borrowed modulus. -/
@[entrypoint precision:=[η]]
public theorem main (width : Nat) (η : Real) (positive : 0 < width)
    (targetPositive : 0 < η) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem width η positive targetPositive) :=
  ⟨algorithm width positive η, algorithm_solves width η positive targetPositive⟩

end
end QuantumAlg.Factoring.ShorStyle
