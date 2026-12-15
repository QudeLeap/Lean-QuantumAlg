/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SelectorResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector

/-! # The real paid X and H predicates only use classical instructions -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width)
    (order zero : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : CWriteRef ctx (.unsignedWord (width + 1))) (oneBit : CInputRef ctx (.unsignedWord 1))
    (index : Fin (width + 1)) (flags : PrefixFlags ctx) (permission : Bool)

local notation "selector" => prefixSelector (model := model) scratch order zero suffix oneBit
  index flags permission

private lemma operations_count_zero (count : Nat)
    (opcode : Fin count → Σ shape, ClassicalOp shape .bit ctx ctx)
    (event : Resource.Event model) (other : ∀ coord, event ≠ .classicalOperation coord)
    (path : (Circuit.forRange count (fun line =>
      BitWord.instruction (execution := model) (opcode line).2 permission)).Path) :
    ResourcePool.count event ((Circuit.forRange count (fun line =>
      BitWord.instruction (execution := model) (opcode line).2 permission)).resourcePool path) =
        0 := by
  induction count with
  | zero => exact ResourcePool.count_zero event
  | succ count tail =>
    exact seq_count_zero permission _ _ event (bitWord_count permission (opcode 0).2 event other)
      (tail (fun line => opcode line.succ)) path

/-- The live prefix selectors add no quantum gates or service calls. -/
lemma prefixSelector_count
    (event : Resource.Event model) (other : ∀ coord, event ≠ .classicalOperation coord)
    (path : (selector).Path) : ResourcePool.count event ((selector).resourcePool path) = 0 := by
  revert path
  unfold prefixSelector checkLowest checkRemainder suffixBit ConstantWord.circuit
  repeat' first
    | exact operations_count_zero permission _ _ event other
    | exact constantFold_count permission _ event other _
    | exact bitWord_count permission _ event other
    | apply seq_count_zero

/-- The real prefix selectors contribute zero quantum time. -/
lemma prefixSelector_quantumTime (path : (selector).Path) : (selector).quantumTime path = 0 := by
  revert path
  unfold prefixSelector checkLowest checkRemainder suffixBit ConstantWord.circuit
  repeat' first
    | exact constantFold_quantumTime permission _ _
    | exact bitWord_quantumTime permission _
    | apply seq_quantumTime_zero
  all_goals intro _
  all_goals rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
