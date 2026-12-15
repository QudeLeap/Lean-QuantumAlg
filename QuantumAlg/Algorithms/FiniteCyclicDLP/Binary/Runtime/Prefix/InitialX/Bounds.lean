/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.SelectorResources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Initial X keeps the actual paid classical tests and their original single-wire cost -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution
open scoped BigOperators

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (index : Fin (width + 1))

local notation "m" => BankModel width oracles
local notation "flag" => readBit (PrefixFlags.x (Bank.prefixFlags bank index))
local notation "checkCode" => bankPrefixSelector (oracles := oracles) bank index
local notation "xGate" => prefixGate (oracles := oracles) (width := width + 1) flag
  (bank.position index) (bank.qubit index) Gate.XOp
local notation "xCode" => Circuit.embed (allowAllocation := false) (ContextEmbedding.identity ctx)
  xGate

private lemma initialXSlot_cnot (path : (bank.initialXSlot (oracles := oracles) index).Path) :
    ResourcePool.count (.gate (model := m) AlgorithmGate.Coordinate.cnot)
      ((bank.initialXSlot (oracles := oracles) index).resourcePool path) = 0 := by
  let event : Resource.Event m := .gate AlgorithmGate.Coordinate.cnot
  have selectorZero := prefixSelector_count (model := m) bank.scratch (readWord bank.order)
    (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit) index (bank.prefixFlags index)
    false event (by
      intro coord impossible
      change Resource.Event.gate (model := m) AlgorithmGate.Coordinate.cnot = _ at impossible
      cases impossible) path.1
  have noCnot (selected : (xGate).Path) :
      ResourcePool.count event ((xGate).resourcePool selected) = 0 := by
    change Unit ⊕ Unit at selected
    cases selected with
    | inl active =>
      cases active
      change ResourcePool.count event
        (ResourcePool.ofList [.gate AlgorithmGate.Coordinate.singleQubit]) = 0
      rw [ResourcePool.count_ofList]
      have different : (.gate (model := m) AlgorithmGate.Coordinate.singleQubit) ≠ event := by
        intro impossible
        unfold event at impossible
        cases impossible
      simp only [List.count_cons, beq_iff_eq, different, ↓reduceIte, List.count_nil, Nat.zero_add]
    | inr idle =>
      cases idle
      exact ResourcePool.count_zero event
  have costs := Circuit.resourcePool_count_seq checkCode xCode event path
  have gateCost := congrArg (ResourcePool.count event)
    (Circuit.resourcePool_embed (allowAllocation := false) (ContextEmbedding.identity ctx)
      xGate path.2)
  exact costs.trans ((congrArg₂ Nat.add selectorZero (gateCost.trans (noCnot path.2))).trans rfl)

private lemma initialXSlot_time (path : (bank.initialXSlot (oracles := oracles) index).Path) :
    (bank.initialXSlot (oracles := oracles) index).quantumTime path ≤ 1 := by
  have selectorZero := prefixSelector_quantumTime (model := m) bank.scratch (readWord bank.order)
    (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit) index (bank.prefixFlags index)
    false path.1
  have decomposed := Circuit.quantumTime_seq checkCode xCode path.1 path.2
  have gateTime := Circuit.quantumTime_embed (allowAllocation := false)
    (ContextEmbedding.identity ctx) xGate path.2
  have value := decomposed.trans ((congrArg₂ Nat.add selectorZero gateTime).trans
    (Nat.zero_add _))
  refine value.le.trans ?_
  let selected : (xGate).Path := path.2
  change (xGate).quantumTime selected ≤ 1
  change Unit ⊕ Unit at selected
  cases selected with
  | inl active =>
    cases active
    exact le_rfl
  | inr idle =>
    cases idle
    exact Nat.zero_le 1

/-- The true chronological X phase adds no CNOT on any complete path. -/
lemma Bank.initialX_cnot
    (path : (Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).Path) :
    ResourcePool.count (.gate (model := m) AlgorithmGate.Coordinate.cnot)
      ((Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).resourcePool path) =
        0 := by
  have counted := Circuit.forRange_event_count (.gate (model := m) AlgorithmGate.Coordinate.cnot)
    (width + 1)
    (bank.initialXSlot (oracles := oracles)) 0 (initialXSlot_cnot bank) path
  simpa only [Nat.mul_zero] using counted

/-- Each actual chronological prefix slot needs at most one quantum layer. -/
lemma Bank.initialX_time
    (path : (Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).Path) :
    (Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).quantumTime path ≤
      width + 1 := by
  have time := Circuit.forRange_depth_le_sum (width + 1) (bank.initialXSlot (oracles := oracles))
    Resource.Event.quantumDuration (fun _ => 1) (initialXSlot_time bank) path
  change (Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))).depth
    Resource.Event.quantumDuration path ≤ _
  have sumLimit : (∑ _index : Fin (width + 1), (1 : Nat)) = width + 1 := by simp
  exact time.trans_eq sumLimit

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
