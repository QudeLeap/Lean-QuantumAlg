/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Resources
import all QuantumAlg.Core.Execution.Time

/-! # The actual borrowed group checks consume only the classical service -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
    {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}

local notation "m" => ExecutionModel.quantum gates oracles BitWord.model
  (ClassicalFiniteGroupOracle.model G)

private lemma groupDispatch_quantumTime
    (operand : CInputRef ctx (.finite (cardinality G)))
    (arms : Fin (cardinality G) → Circuit m ctx ctx)
    (zero : ∀ label path, (arms label).quantumTime path = 0)
    (remaining : Nat) (targets : Fin (remaining + 1) → Fin (cardinality G))
    (path : (Circuit.switchWithTargets operand arms remaining targets).Path) :
    (Circuit.switchWithTargets operand arms remaining targets).quantumTime path = 0 := by
  induction remaining with
  | zero => exact zero (targets 0) path
  | succ remaining ih =>
    cases path with
    | inl selected => exact zero (targets 0) selected
    | inr later => exact ih (fun index => targets index.succ) later

private lemma groupOperand_quantumTime (input : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G))
    (result : CWriteRef ctx .bit)
    (path : (groupOperand (gates := gates) (oracles := oracles) input operation result).Path) :
    (groupOperand (gates := gates) (oracles := oracles) input operation result).quantumTime
      path = 0 :=
  groupDispatch_quantumTime input (fun label => groupQuery (operation label) result)
    (fun _ _ => Circuit.quantumTime_classicalQuery _ _) ((cardinality G : Nat) - 1)
    (Circuit.switchIndexEquiv (cardinality G)) path

private lemma groupPower_quantumTime (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (result : CWriteRef ctx .bit)
    (path : (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).Path) :
    (groupPowerStep (gates := gates) (oracles := oracles) generator bit result).quantumTime
      path = 0 := by
  let square := groupQuery (G := G) (gates := gates) (oracles := oracles) .square result
  let multiply := groupOperand (gates := gates) (oracles := oracles)
    generator Query.multiplyRight result
  let select := Circuit.ifBit bit multiply
    (Circuit.id (model := m) (allowAllocation := true) ctx)
  have separated := Circuit.quantumTime_seq square select path.1 path.2
  have off : select.quantumTime path.2 = 0 := by
    generalize path.2 = branch
    cases branch with
    | inl continued =>
      exact groupOperand_quantumTime (gates := gates) (oracles := oracles) generator
        Query.multiplyRight result continued
    | inr idle => exact Circuit.quantumTime_id (model := m) ctx idle
  have on : square.quantumTime path.1 = 0 := Circuit.quantumTime_classicalQuery _ _
  exact separated.trans (congrArg₂ Nat.add on off)

private lemma groupRange_quantumTime (generator : CInputRef ctx (.finite (cardinality G)))
    (result : CWriteRef ctx .bit) (width : Nat) (bits : Fin width → CInputRef ctx .bit)
    (path : (Circuit.forRange width (fun index =>
      groupPowerStep (gates := gates) (oracles := oracles) generator (bits index) result)).Path) :
    Circuit.quantumTime (Circuit.forRange width (fun index =>
      groupPowerStep (gates := gates) (oracles := oracles) generator (bits index) result))
      path = 0 := by
  induction width with
  | zero => exact Circuit.quantumTime_id (model := m) ctx path
  | succ width ih =>
    let first := groupPowerStep (gates := gates) (oracles := oracles) generator (bits 0) result
    let rest := Circuit.forRange width (fun index =>
      groupPowerStep (gates := gates) (oracles := oracles) generator (bits index.succ) result)
    exact (Circuit.quantumTime_seq first rest path.1 path.2).trans
      (congrArg₂ Nat.add (groupPower_quantumTime generator (bits 0) result path.1)
        (ih (fun index => bits index.succ) path.2))

/-- The same original finite-service queries add zero quantum time to the actual recovery. -/
lemma groupCheck_quantumTime {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (result : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles) generator target candidate
      result).Path) :
    Circuit.quantumTime
      (groupCheck (gates := gates) (oracles := oracles) generator target candidate result) path =
      0 := by
  let reset := groupQuery (G := G) (gates := gates) (oracles := oracles) .reset result
  let scan := Circuit.forRange width (fun index => groupPowerStep (gates := gates)
    (oracles := oracles) generator (.wordBitGet candidate index) result)
  let finish := groupOperand (gates := gates) (oracles := oracles) target Query.equals result
  have first : reset.quantumTime path.1 = 0 := Circuit.quantumTime_classicalQuery _ _
  have second := groupRange_quantumTime (gates := gates) (oracles := oracles) generator
    result width (fun index => .wordBitGet candidate index) path.2.1
  have last := groupOperand_quantumTime (gates := gates) (oracles := oracles) target Query.equals
    result path.2.2
  have tail := (Circuit.quantumTime_seq scan finish path.2.1 path.2.2).trans
    (congrArg₂ Nat.add second last)
  exact (Circuit.quantumTime_seq reset (scan.seq finish) path.1 path.2).trans
    (congrArg₂ Nat.add first tail)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
