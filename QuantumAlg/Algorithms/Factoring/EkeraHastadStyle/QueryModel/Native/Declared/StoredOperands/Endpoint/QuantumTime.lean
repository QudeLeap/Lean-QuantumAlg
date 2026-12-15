/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.QuantumTime.Round

/-! # The completed actual execution retains the original parallel quantum time -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Sixteen native member paths per batch, with the original reset count. -/
def completedQuantumTimeLimit (N count : Nat) : Nat :=
  16 * count * memberQuantumTimeBound N + (17 * count - 1) * resetQuantumTime N

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma repeated_quantumTime_le {ctx : RuntimeCtx .quantum} (count cap : Nat)
    (step : Fin count → Circuit (model N) ctx ctx)
    (bounded : ∀ index path, (step index).quantumTime path ≤ cap)
    (path : (Circuit.forRange count step).Path) :
    (Circuit.forRange count step).quantumTime path ≤ count * cap := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    change (step 0).quantumTime path.1 +
      (Circuit.forRange count (fun index => step index.succ)).quantumTime path.2 ≤ _
    have left := bounded 0 path.1
    have right := ih (fun index => step index.succ) (fun index => bounded index.succ) path.2
    exact (Nat.add_le_add left right).trans_eq
      ((Nat.add_comm cap (count * cap)).trans (Nat.succ_mul count cap).symm)

private lemma complete_quantumTime_formula (later member reset : Nat) :
    (16 * member + 16 * reset) + later * (16 * member + 17 * reset) =
      16 * (later + 1) * member + (17 * (later + 1) - 1) * reset := by
  have resetCount : 17 * (later + 1) - 1 = 17 * later + 16 := by omega
  rw [resetCount]
  ring

private lemma seq_quantumTime_le {pre middle post : RuntimeCtx .quantum}
    (first : Circuit (model N) pre middle) (last : Circuit (model N) middle post)
    (path : (first.seq last).Path) (leftCap rightCap : Nat)
    (left : first.quantumTime path.1 ≤ leftCap)
    (right : last.quantumTime path.2 ≤ rightCap) :
    (first.seq last).quantumTime path ≤ leftCap + rightCap := by
  rw [show path = (path.1, path.2) from rfl, Circuit.quantumTime_seq]
  exact Nat.add_le_add left right

include input in
private lemma completedPositive_quantumTime_le (laterCount : Nat)
    (path : (completedPositiveRun base noQuantum N modulus laterCount).code.Path) :
    (completedPositiveRun base noQuantum N modulus laterCount).code.quantumTime path ≤
      completedQuantumTimeLimit N (laterCount + 1) := by
  let first := firstCompleted base noQuantum N modulus
  let step := fun _ : Fin laterCount => nextCompleted base noQuantum N modulus
  let tail := Circuit.forRange laterCount step
  have earlier := firstCompleted_quantumTime_le base noQuantum N modulus input path.1
  have later : tail.quantumTime path.2 ≤
      laterCount * (16 * memberQuantumTimeBound N + 17 * resetQuantumTime N) :=
    repeated_quantumTime_le N laterCount _ step
      (fun _ => nextCompleted_quantumTime_le base noQuantum N modulus input) path.2
  exact (seq_quantumTime_le N first tail path _ _ earlier later).trans_eq
    (complete_quantumTime_formula laterCount (memberQuantumTimeBound N) (resetQuantumTime N))

include input in
/-- The actual zero and positive completed execution retains the original upper bound. -/
lemma completedRun_quantumTime_le (count : Nat)
    (path : (completedRun base noQuantum N modulus count).code.Path) :
    (completedRun base noQuantum N modulus count).code.quantumTime path ≤
      completedQuantumTimeLimit N count := by
  cases count with
  | zero => exact Nat.zero_le _
  | succ count => exact completedPositive_quantumTime_le base noQuantum N modulus input count path

include input in
/-- The borrowed-modulus entry has the original width and whole-run quantum-time allowance. -/
lemma borrowedRun_quantumTime_le (count : Nat)
    (path : (borrowedRun base noQuantum N count).code.Path) :
    (borrowedRun base noQuantum N count).code.quantumTime path ≤
      completedQuantumTimeLimit N count :=
  completedRun_quantumTime_le (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) input count path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
