/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Forward
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty

/-! # Native resources of the paired EEA body, cycles and complete program -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

private lemma body_nativePool (width : Nat) (enough : 2 ≤ width.size) :
    (bodyProgram width enough).eventCost = (ControlledShiftBlock.program width false).eventCost +
      ((arithmeticProgram width
        (NativeMicrostep.positive_of_enough width enough) false).eventCost +
        ((ControlledSignQuotient.program width).eventCost +
          ((arithmeticProgram width
            (NativeMicrostep.positive_of_enough width enough) true).eventCost +
            ((ControlledShiftBlock.program width true).eventCost +
              ((ControlledPhaseUpdates.program width enough false).eventCost +
                (ControlledPhaseUpdates.program width enough true).eventCost))))) := by rfl

private lemma body_native_bound (width : Nat) (enough : 2 ≤ width.size)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (first second third fourth fifth sixth seventh : Nat)
    (firstBound : ResourcePool.count focus
      (ControlledShiftBlock.program width false).eventCost ≤ first)
    (secondBound : ResourcePool.count focus (arithmeticProgram width
      (NativeMicrostep.positive_of_enough width enough) false).eventCost ≤ second)
    (thirdBound : ResourcePool.count focus (ControlledSignQuotient.program width).eventCost ≤ third)
    (fourthBound : ResourcePool.count focus (arithmeticProgram width
      (NativeMicrostep.positive_of_enough width enough) true).eventCost ≤ fourth)
    (fifthBound : ResourcePool.count focus
      (ControlledShiftBlock.program width true).eventCost ≤ fifth)
    (sixthBound : ResourcePool.count focus
      (ControlledPhaseUpdates.program width enough false).eventCost ≤ sixth)
    (seventhBound : ResourcePool.count focus
      (ControlledPhaseUpdates.program width enough true).eventCost ≤ seventh) :
    ResourcePool.count focus (bodyProgram width enough).eventCost ≤
      first + (second + (third + (fourth + (fifth + (sixth + seventh))))) := by
  simp only [body_nativePool, ResourcePool.count_add]
  exact Nat.add_le_add firstBound (Nat.add_le_add secondBound (Nat.add_le_add thirdBound
    (Nat.add_le_add fourthBound (Nat.add_le_add fifthBound
      (Nat.add_le_add sixthBound seventhBound)))))

private lemma body_native_time_bound (width : Nat) (enough : 2 ≤ width.size)
    (first second third fourth fifth sixth seventh : Nat)
    (firstBound : (ControlledShiftBlock.program width false).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ first)
    (secondBound : (arithmeticProgram width
      (NativeMicrostep.positive_of_enough width enough) false).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ second)
    (thirdBound : (ControlledSignQuotient.program width).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ third)
    (fourthBound : (arithmeticProgram width
      (NativeMicrostep.positive_of_enough width enough) true).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ fourth)
    (fifthBound : (ControlledShiftBlock.program width true).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ fifth)
    (sixthBound : (ControlledPhaseUpdates.program width enough false).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ sixth)
    (seventhBound : (ControlledPhaseUpdates.program width enough true).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ seventh) :
    (bodyProgram width enough).evaluatedEventDepth Resource.Event.quantumDuration ≤
      first + (second + (third + (fourth + (fifth + (sixth + seventh))))) := by
  simp only [bodyProgram, UnitaryCircuit.evaluatedEventDepth_seq]
  exact Nat.add_le_add firstBound (Nat.add_le_add secondBound (Nat.add_le_add thirdBound
    (Nat.add_le_add fourthBound (Nat.add_le_add fifthBound
      (Nat.add_le_add sixthBound seventhBound)))))

/-- Every actual cycle contains four complete body pools and the unchanged full boundary. -/
lemma cycleProgram_nativePool (width : Nat) (enough : 2 ≤ width.size) :
    (cycleProgram width enough).eventCost = 4 • (bodyProgram width enough).eventCost +
      (ControlledBoundary.program width enough).eventCost := by
  simp only [cycleProgram, UnitaryCircuit.seq_eventCost]
  abel

private lemma iterate_cycle_nativePool (width count : Nat) (enough : 2 ≤ width.size) :
    (UnitaryCircuit.iterate count (cycleProgram width enough)).eventCost =
      (4 * count) • (bodyProgram width enough).eventCost +
        count • (ControlledBoundary.program width enough).eventCost := by
  rw [UnitaryCircuit.iterate_eventCost, cycleProgram_nativePool, nsmul_add, smul_smul,
    Nat.mul_comm count 4]

/-- Exact full native event multiplicities follow this same actual program's assembly. -/
lemma program_nativePool (modulus : Nat) (nontrivial : 1 < modulus) :
    (program modulus nontrivial).eventCost =
      (ControlledInitialization.loadProgram modulus).eventCost +
        (ControlledInitialization.program modulus).eventCost +
        (4 * (2 * modulus.size - 1)) •
          (bodyProgram modulus.size
            (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost +
        (2 * modulus.size - 1) •
          (ControlledBoundary.program modulus.size
            (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost +
        (ControlledCompletion.program modulus).eventCost +
        (ControlledCompletion.unloadProgram modulus).eventCost := by
  simp only [program, UnitaryCircuit.seq_eventCost, iterate_cycle_nativePool]
  abel

/-- Actual time follows the internal schedules of these same retained components. -/
lemma program_quantumTime_native (modulus : Nat) (nontrivial : 1 < modulus) :
    (program modulus nontrivial).evaluatedEventDepth Resource.Event.quantumDuration =
      (ControlledInitialization.loadProgram modulus).evaluatedEventDepth
          Resource.Event.quantumDuration +
        (ControlledInitialization.program modulus).evaluatedEventDepth
          Resource.Event.quantumDuration +
        (2 * modulus.size - 1) *
          (4 * (bodyProgram modulus.size
            (PredicateLayout.modulus_length_width modulus nontrivial)).evaluatedEventDepth
              Resource.Event.quantumDuration +
            (ControlledBoundary.program modulus.size
              (PredicateLayout.modulus_length_width modulus nontrivial)).evaluatedEventDepth
                Resource.Event.quantumDuration) +
        (ControlledCompletion.program modulus).evaluatedEventDepth
          Resource.Event.quantumDuration +
        (ControlledCompletion.unloadProgram modulus).evaluatedEventDepth
          Resource.Event.quantumDuration := by
  simp only [program, UnitaryCircuit.evaluatedEventDepth_seq, iterate_cycle_quantumTime]
  omega

lemma program_dagger_nativePool (modulus : Nat) (nontrivial : 1 < modulus) :
    ((program modulus nontrivial).dagger
      (AlgorithmGate.oracleFreeAdjoints .empty)).eventCost =
        (program modulus nontrivial).eventCost :=
  AlgorithmGate.algorithmGate_emptyAdjoints_eventCost _

lemma program_dagger_quantumTime_native (modulus : Nat) (nontrivial : 1 < modulus) :
    ((program modulus nontrivial).dagger
      (AlgorithmGate.oracleFreeAdjoints .empty)).evaluatedEventDepth
        Resource.Event.quantumDuration =
      (program modulus nontrivial).evaluatedEventDepth Resource.Event.quantumDuration :=
  AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime _

private lemma forward_native_bound (modulus : Nat) (nontrivial : 1 < modulus)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (load initial body boundary finish unload : Nat)
    (loadBound : ResourcePool.count focus
      (ControlledInitialization.loadProgram modulus).eventCost ≤ load)
    (initialBound : ResourcePool.count focus
      (ControlledInitialization.program modulus).eventCost ≤ initial)
    (bodyBound : ResourcePool.count focus (bodyProgram modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost ≤ body)
    (boundaryBound : ResourcePool.count focus (ControlledBoundary.program modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost ≤ boundary)
    (finishBound : ResourcePool.count focus
      (ControlledCompletion.program modulus).eventCost ≤ finish)
    (unloadBound : ResourcePool.count focus
      (ControlledCompletion.unloadProgram modulus).eventCost ≤ unload) :
    ResourcePool.count focus (program modulus nontrivial).eventCost ≤
      load + initial + (4 * (2 * modulus.size - 1)) * body +
        (2 * modulus.size - 1) * boundary + finish + unload := by
  rw [program_nativePool]
  simp only [ResourcePool.count_add, ResourcePool.count_nsmul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add loadBound initialBound) (Nat.mul_le_mul_left _ bodyBound))
      (Nat.mul_le_mul_left _ boundaryBound)) finishBound) unloadBound

private lemma forward_native_exact (modulus : Nat) (nontrivial : 1 < modulus)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (load initial body boundary finish unload : Nat)
    (loadEq : ResourcePool.count focus
      (ControlledInitialization.loadProgram modulus).eventCost = load)
    (initialEq : ResourcePool.count focus
      (ControlledInitialization.program modulus).eventCost = initial)
    (bodyEq : ResourcePool.count focus (bodyProgram modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost = body)
    (boundaryEq : ResourcePool.count focus (ControlledBoundary.program modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).eventCost = boundary)
    (finishEq : ResourcePool.count focus
      (ControlledCompletion.program modulus).eventCost = finish)
    (unloadEq : ResourcePool.count focus
      (ControlledCompletion.unloadProgram modulus).eventCost = unload) :
    ResourcePool.count focus (program modulus nontrivial).eventCost =
      load + initial + (4 * (2 * modulus.size - 1)) * body +
        (2 * modulus.size - 1) * boundary + finish + unload := by
  rw [program_nativePool]
  simp only [ResourcePool.count_add, ResourcePool.count_nsmul,
    loadEq, initialEq, bodyEq, boundaryEq, finishEq, unloadEq]

private lemma forward_time_bound (modulus : Nat) (nontrivial : 1 < modulus)
    (load initial body boundary finish unload : Nat)
    (loadBound : (ControlledInitialization.loadProgram modulus).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ load)
    (initialBound : (ControlledInitialization.program modulus).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ initial)
    (bodyBound : (bodyProgram modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ body)
    (boundaryBound : (ControlledBoundary.program modulus.size
      (PredicateLayout.modulus_length_width modulus nontrivial)).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ boundary)
    (finishBound : (ControlledCompletion.program modulus).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ finish)
    (unloadBound : (ControlledCompletion.unloadProgram modulus).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ unload) :
    (program modulus nontrivial).evaluatedEventDepth Resource.Event.quantumDuration ≤
      load + initial + (2 * modulus.size - 1) * (4 * body + boundary) + finish + unload := by
  rw [program_quantumTime_native]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add loadBound initialBound)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 4 bodyBound) boundaryBound)))
      finishBound) unloadBound

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
