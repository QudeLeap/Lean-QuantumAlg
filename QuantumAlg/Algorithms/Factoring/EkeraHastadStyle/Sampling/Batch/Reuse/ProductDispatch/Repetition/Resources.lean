/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Accounting
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Budget
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed

/-! # Original complete path budgets for chronological literal rounds -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU

noncomputable section

variable (N : Nat) (ctx : RuntimeCtx .quantum) (wires : BankWires N ctx)
  (parameter : Parameter N ctx) (cells : Readouts N ctx)

private abbrev eventBudget :=
  RuntimeRound.eventEnvelope (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N

private abbrev unitDepthLimit :=
  RuntimeRound.unitDepthBound (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N

/-- Every actual repeated round pays its full original native-coordinate budget. -/
lemma codeFrom_pool_le (count : Nat) (path : (codeFrom N ctx wires parameter cells count).Path) :
    (codeFrom N ctx wires parameter cells count).resourcePool path ≤ count • eventBudget N := by
  induction count generalizing ctx with
  | zero =>
    change (0 : ResourcePool RuntimeRound.Fixed.model) ≤ 0 • eventBudget N
    rw [zero_nsmul]
  | succ count induction =>
    let head := atHead N wires parameter cells
    let tail := codeFrom N (next N ctx) (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) count
    let headPath : head.Path := path.2.1
    let tailPath : tail.Path := path.2.2
    have first := round_pool_le N (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) (RuntimeResults.head (shortLogBits N) (tradeoffBits N)
        (arithmeticBits N) ctx) headPath
    have rest := induction (next N ctx) (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) tailPath
    change ResourcePool.ofList ([] ++ (head.eventTrace headPath ++ tail.eventTrace tailPath)) ≤ _
    rw [List.nil_append, ResourcePool.ofList_append, succ_nsmul]
    exact (add_le_add first rest).trans_eq (add_comm _ _)

/-- Actual dependency paths include each complete native measured suffix before the next round. -/
lemma codeFrom_unitDepth_le (count : Nat)
    (path : (codeFrom N ctx wires parameter cells count).Path) :
    (codeFrom N ctx wires parameter cells count).depth (fun _ => 1) path ≤
      count * unitDepthLimit N := by
  induction count generalizing ctx with
  | zero =>
    change 0 ≤ 0 * unitDepthLimit N
    exact Nat.zero_le _
  | succ count induction =>
    let head := atHead N wires parameter cells
    let tail := codeFrom N (next N ctx) (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) count
    let headPath : head.Path := path.2.1
    let tailPath : tail.Path := path.2.2
    have first := round_unitDepth_le N (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) (RuntimeResults.head (shortLogBits N) (tradeoffBits N)
        (arithmeticBits N) ctx) headPath
    have rest := induction (next N ctx) (liftWires N wires) (liftParameter N parameter)
      (liftCells N cells) tailPath
    change 0 + (head.depth (fun _ => 1) headPath + tail.depth (fun _ => 1) tailPath) ≤ _
    rw [Nat.zero_add, Nat.succ_mul]
    exact (Nat.add_le_add first rest).trans_eq (Nat.add_comm _ _)

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
