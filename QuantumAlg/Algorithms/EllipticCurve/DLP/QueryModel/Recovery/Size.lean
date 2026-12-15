/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling.Reuse.Size
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling.Reuse.NativeSize
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.CandidateCheckSize
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Round

/-! # Stored syntax of the complete original declared-query ECDLP execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

open Execution ClassicalRoutines.EllipticCurve.CandidateCheck.Native

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Charge the one-time bank allocation and every stored child of the original retry program. -/
lemma code_size_le (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count resetBound nativeBound attemptBound : Nat)
    (resets : (Sampling.Reuse.reset (allowAllocation := false) I).size ≤ resetBound)
    (native : (Sampling.Reuse.nativeProgram I expansion).size ≤ nativeBound)
    (attempt : (persistentAttempt (model := Sampling.executionModel I)
        (curve E) (modulus I nontrivial) (Sampling.Reuse.sampleInput I)
        (baseInput I) (targetInput I)).size ≤ attemptBound) :
    (code I expansion nontrivial count).size ≤
      2 * Sampling.sampleWidth I + 25 +
        count * (5 + 2 * resetBound + nativeBound + 2 * Sampling.sampleWidth I +
          attemptBound + 3) := by
  have sample := Sampling.Reuse.code_size_le I expansion resetBound nativeBound resets native
  have tailBound := sampledRecoveryTail_size_le (Sampling.Reuse.code (allowAllocation := false) I
      expansion) count (curve E) (modulus I nontrivial)
    (Sampling.Reuse.sampleInput I) (baseInput I) (targetInput I)
    (5 + 2 * resetBound + nativeBound + 2 * Sampling.sampleWidth I) attemptBound sample attempt
  rw [code, Circuit.circuit_seq_size, Sampling.Reuse.initialCode_size]
  change 1 + (2 * Sampling.sampleWidth I + 5) +
    (sampledRecoveryTail (Sampling.Reuse.code (allowAllocation := false) I expansion)
      count (curve E) (modulus I nontrivial)
      (Sampling.Reuse.sampleInput I) (baseInput I) (targetInput I)).size ≤ _
  omega

/-- Width-indexed syntax allowance for one actual original checked round. -/
def roundSizeLimit (I : ECDLPInstance E) : Nat :=
  let field := fieldWidth E
  let width := scalarWidth I
  let samples := width + width
  let reset := 8 * (samples + (1 + 2 * field)) + 1
  let sample := 27 + 82 * width + 44 * (width * width + 4 * width + 2 * (width / 2) + 4)
  let attempt := width * (272 * field + 1672) + 274
  5 + 2 * reset + sample + 2 * samples + attempt + 2

/-- The first round also stores the original bank and seven retained allocations. -/
def firstRoundSizeLimit (I : ECDLPInstance E) : Nat :=
  2 * Sampling.sampleWidth I + 20 + roundSizeLimit I

/-- The full run stores the one-time setup, chronological rounds, and final pack. -/
def wholeSizeLimit (I : ECDLPInstance E) (count : Nat) : Nat :=
  2 * Sampling.sampleWidth I + 25 + count * (roundSizeLimit I + 1)

/-- The original sampler embedding and persistent arithmetic form one real round. -/
lemma full_round_size_le (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) :
    (round I expansion nontrivial).size ≤ roundSizeLimit I := by
  have sample := Sampling.Reuse.code_size_le (allowAllocation := false) I expansion _ _
    (Sampling.Reuse.reset_size_le I) (Sampling.Reuse.nativeProgram_size_le I expansion)
  have attempt := persistentAttempt_size_le (model := Sampling.executionModel I)
    (curve E) (modulus I nontrivial) (Sampling.Reuse.sampleInput I) (baseInput I) (targetInput I)
  change (sampledAttempt (Sampling.Reuse.code (allowAllocation := false) I expansion)
    (curve E) (modulus I nontrivial) (Sampling.Reuse.sampleInput I) (baseInput I)
    (targetInput I)).size ≤ roundSizeLimit I
  rw [sampledAttempt, Circuit.circuit_seq_size, sampleUnderPersistent, Circuit.circuit_embed_size]
  simp only [roundSizeLimit, fieldWidth, scalarWidth]
  simp only [Sampling.sampleWidth, Layout.totalQubits, Layout.pointWidth] at sample
  simp only [fieldWidth, scalarWidth] at attempt
  omega

/-- Fully numerical syntax cap for the unchanged owned bank and original count of paid rounds. -/
lemma full_code_size_le (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count : Nat) :
    let field := fieldWidth E
    let width := FiniteCyclicDLP.orderWidth (problem I)
    let samples := width + width
    (code I expansion nontrivial count).size ≤
      2 * samples + 25 + count *
        (5 + 2 * (8 * (samples + (1 + 2 * field)) + 1) +
          (27 + 82 * width + 44 * (width * width + 4 * width + 2 * (width / 2) + 4)) +
          2 * samples + (width * (272 * field + 1672) + 274) + 3) := by
  exact code_size_le I expansion nontrivial count _ _ _
    (Sampling.Reuse.reset_size_le I) (Sampling.Reuse.nativeProgram_size_le I expansion)
    (persistentAttempt_size_le (model := Sampling.executionModel I)
      (curve E) (modulus I nontrivial) (Sampling.Reuse.sampleInput I)
      (baseInput I) (targetInput I))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
