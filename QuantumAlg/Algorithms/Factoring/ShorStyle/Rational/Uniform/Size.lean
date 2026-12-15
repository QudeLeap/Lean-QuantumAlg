/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Static rational capacity counts both stored children and every selected-loop constructor -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma evenRecover_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (evenRecover modulus parameter phase output).size = 14 + (8 * width + 29) := by
  refine ClassicalWorkspace.withCells_size (model := CapacityQuery.model width) ctx
    (CapacityRound.fields width) (evenRecoveryBody modulus parameter phase output)
    (8 * width + 29) ?_
  intro inner cells distinct transport separated
  let placed := CapacityRound.refs cells transport modulus parameter phase output
  change (Circuit.seq (CapacityRecovery.clear placed.zero)
    (.seq (ConstantWord.circuit placed.one 1) (CapacityRecovery.even placed))).size = _
  have cleared :
      (CapacityRecovery.clear (model := CapacityQuery.model width) placed.zero).size = 1 := rfl
  simp only [Circuit.circuit_seq_size, cleared, ConstantWord.constantWord_size,
    CapacityRecovery.even, CapacityRecovery.verifyAndPack_size]
  omega

private lemma evenAttempt_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) :
    (evenAttempt modulus refs).size = 12 * width + 61 := by
  unfold evenAttempt paidEven
  simp only [Circuit.circuit_seq_size, Circuit.circuit_retain_size, evenRecover_size,
    CapacityMachine.observation_allocate_size, CapacityMachine.feedback_size]
  omega

private lemma attempt_size_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    (parityAttempt modulus refs wires).size + 1 ≤ 92 * width ^ 2 + 487 * width + 962 := by
  have odd := CapacityMachine.attempt_size_le modulus refs wires
  have closed : CapacityMachine.attemptSize width + 1 = 92 * width ^ 2 + 475 * width + 900 :=
    Nat.add_left_cancel (by simpa only [CapacityMachine.codeSizeLimit, Nat.one_mul] using
      CapacityMachine.codeSizeLimit_literal width 1)
  rw [parityAttempt, Circuit.circuit_ifBit_size, evenAttempt_size]
  omega

private lemma parityBody_size_le (count : Nat) : ∀ {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires),
    (parityBody count modulus refs wires).size ≤
      1 + count * (92 * width ^ 2 + 487 * width + 962) := by
  induction count with
  | zero =>
      intro ctx modulus refs wires
      change 1 ≤ 1 + 0 * _
      simp
  | succ count induction =>
      intro ctx modulus refs wires
      have first := attempt_size_le modulus refs wires
      have later := induction (CapacityLoop.nextInput modulus width)
        (CapacityLoop.nextFeedback refs) (CapacityLoop.nextWires wires)
      change 1 + (parityAttempt modulus refs wires).size +
        (parityBody count (CapacityLoop.nextInput modulus width)
          (CapacityLoop.nextFeedback refs) (CapacityLoop.nextWires wires)).size ≤ _
      have first' : 1 + (parityAttempt modulus refs wires).size ≤
          92 * width ^ 2 + 487 * width + 962 := by simpa only [Nat.add_comm] using first
      calc
        _ ≤ (92 * width ^ 2 + 487 * width + 962) +
            (1 + count * (92 * width ^ 2 + 487 * width + 962)) := Nat.add_le_add first' later
        _ = _ := by ring

/-- The same uniform rational code counts both stored arms even on fixed input parity. -/
lemma runAtCount_codeSize_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (modulus : CInputRef base (.unsignedWord (width + 1)))
    (count : Nat) : (runAtCount base noQuantum width positive modulus count).code.size ≤
      17 + count * (92 * width ^ 2 + 487 * width + 962) := by
  cases count with
  | zero =>
      change (CapacityZero.run base noQuantum width positive).code.size ≤ _
      rw [CapacityZero.run_codeSize, Nat.zero_mul, Nat.add_zero]
  | succ count =>
      have tail := parityBody_size_le (count + 1) (CapacityMachine.liftInput base noQuantum
        width modulus) (CapacityMachine.refs base noQuantum width)
        (CapacityMachine.bankWires base noQuantum width)
      have packed : (CapacityLoop.pack (count + 1) (CapacityMachine.refs base noQuantum
          width)).size = 1 := rfl
      simp only [runAtCount, Circuit.circuit_seq_size, CapacityMachine.ready_size, parityCode,
        packed]
      omega

end

end QuantumAlg.Factoring.ShorStyle.Rational
