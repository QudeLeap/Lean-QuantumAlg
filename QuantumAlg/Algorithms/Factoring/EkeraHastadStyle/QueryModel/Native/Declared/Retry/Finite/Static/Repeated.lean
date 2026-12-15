/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Static.Batches
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Repeated

/-! # Static size of the original completed EH retry schedule -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  {N : Nat} (input : Input N)

/-- The configured repetition count pays the complete syntax of every independently reset batch. -/
lemma originalCompletedRun_size_le (laterCount : Nat) :
    (Cleanup.completedRun base noQuantum N input laterCount).code.size ≤
      originalCompletedSize N (laterCount + 1) := by
  let first := (firstCompletedAlgorithm base noQuantum input).run.code
  let next := Cleanup.nextCompletedCode base noQuantum N input
  let repeatCode := Circuit.forRange laterCount (fun _ => next)
  have head : first.size ≤ originalFirstCompletedSize N :=
    originalFirstCompleted_size_le base noQuantum N input
  have tail : repeatCode.size ≤ 1 + laterCount * (originalNextCompletedSize N + 1) :=
    Circuit.forRange_size_le laterCount (originalNextCompletedSize N) _
      (fun _ => originalNextCompleted_size_le base noQuantum N input)
  calc
    _ = 1 + first.size + repeatCode.size := Circuit.circuit_seq_size first repeatCode
    _ ≤ (1 + originalFirstCompletedSize N) +
        (1 + laterCount * (originalNextCompletedSize N + 1)) :=
      Nat.add_le_add (Nat.add_le_add_left head 1) tail
    _ = originalCompletedSize N (laterCount + 1) := by
      simp only [originalCompletedSize]
      omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
