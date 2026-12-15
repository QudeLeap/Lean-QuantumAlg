/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics

/-! # Comparing two additive charges along the same retry path -/

namespace QuantumAlg.Circuit.PathMetric

noncomputable section

open Execution

variable {model : ExecutionModel} (left right : PathMetric model) (a b : Nat)
  {initial live final : RuntimeCtx model.kind}

/-- Sum a pointwise comparison without discarding the association between the two costs. -/
private lemma compare_repeated (body : Circuit model live live)
    (step : ∀ path, a * left.charge body path ≤ b * right.charge body path)
    (count : Nat) (path : (Circuit.forRange count (fun _ => body)).Path) :
    a * left.charge (Circuit.forRange count (fun _ => body)) path ≤
      b * right.charge (Circuit.forRange count (fun _ => body)) path := by
  induction count with
  | zero =>
    exact ((congrArg (a * ·) (left.empty path)).trans (Nat.mul_zero a)).trans_le
      (Nat.zero_le _)
  | succ n ih =>
    let tail := Circuit.forRange n (fun _ => body)
    change (body.seq tail).Path at path
    change a * left.charge (body.seq tail) path ≤ b * right.charge (body.seq tail) path
    rw [left.serial, right.serial, Nat.mul_add a, Nat.mul_add b]
    exact Nat.add_le_add (step path.1) (ih path.2)

/-- A terminal reset may be charged to the first attempt. Skipped iterations may cost zero. -/
lemma compare_retry (first : Circuit model initial live) (body : Circuit model live live)
    (terminal : Circuit model live final)
    (ends : ∀ p q, a * (left.charge first p + left.charge terminal q) ≤
      b * (right.charge first p + right.charge terminal q))
    (step : ∀ p, a * left.charge body p ≤ b * right.charge body p)
    (count : Nat) (path : ((first.seq (.forRange count fun _ => body)).seq terminal).Path) :
    a * left.charge ((first.seq (.forRange count fun _ => body)).seq terminal) path ≤
      b * right.charge ((first.seq (.forRange count fun _ => body)).seq terminal) path := by
  let rest := Circuit.forRange count fun _ => body
  rw [left.serial (first.seq rest), right.serial (first.seq rest),
    left.serial first, right.serial first, Nat.add_right_comm, Nat.add_right_comm
      (right.charge first _), Nat.mul_add a, Nat.mul_add b]
  exact Nat.add_le_add (ends path.1.1 path.2)
    (compare_repeated left right a b body step count path.1.2)

end

end QuantumAlg.Circuit.PathMetric
