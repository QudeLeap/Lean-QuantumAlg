/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Execution
import all QuantumAlg.Core.Execution.Time

/-! # Accumulate native charges through the exact actual paid gap schedule record -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev Model (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} {permission : Bool}
    (code : SlotPair width → Circuit (Model width oracles) ctx ctx permission)
    (record : (pair : SlotPair width) → Store ctx → Store ctx × (code pair).Path)
    (valid : Store ctx → Prop)
    (preserves : ∀ pair store, valid store → valid (record pair store).1)

local notation "program" => slotFold code
local notation "actual" => slotFoldRecord code record

include preserves in
/-- The native count of the real stored sequence is the sum of its actual per-slot charges. -/
lemma slotFold_record_count (event : Resource.Event (Model width oracles))
    (charge : SlotPair width → Nat)
    (each : ∀ pair store, valid store →
      ResourcePool.count event ((code pair).resourcePool (record pair store).2) = charge pair)
    (pairs : List (SlotPair width)) (store : Store ctx) (initial : valid store) :
    ResourcePool.count event ((program pairs).resourcePool (actual pairs store).2) =
      (pairs.map charge).sum := by
  induction pairs generalizing store with
  | nil => exact ResourcePool.count_zero event
  | cons pair tail ih =>
    let next := (record pair store).1
    let leftPath := (record pair store).2
    let rightPath := (actual tail next).2
    change ResourcePool.count event (((code pair).seq (program tail)).resourcePool
      (leftPath, rightPath)) = charge pair + (tail.map charge).sum
    exact (Circuit.resourcePool_count_seq (code pair) (program tail) event
      (leftPath, rightPath)).trans
        (congrArg₂ Nat.add (each pair store initial)
          (ih next (preserves pair store initial)))

include preserves in
/-- The serial span of the real record adds the native slot bounds. -/
lemma slotFold_record_quantumTime_le (charge : SlotPair width → Nat)
    (each : ∀ pair store, valid store →
      (code pair).quantumTime (record pair store).2 ≤ charge pair)
    (pairs : List (SlotPair width)) (store : Store ctx) (initial : valid store) :
    (program pairs).quantumTime (actual pairs store).2 ≤ (pairs.map charge).sum := by
  induction pairs generalizing store with
  | nil => exact Nat.le_refl 0
  | cons pair tail ih =>
    let next := (record pair store).1
    let leftPath := (record pair store).2
    let rightPath := (actual tail next).2
    change ((code pair).seq (program tail)).quantumTime (leftPath, rightPath) ≤
      charge pair + (tail.map charge).sum
    exact (Circuit.quantumTime_seq (code pair) (program tail) leftPath rightPath).le.trans
      (Nat.add_le_add (each pair store initial) (ih next (preserves pair store initial)))

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
