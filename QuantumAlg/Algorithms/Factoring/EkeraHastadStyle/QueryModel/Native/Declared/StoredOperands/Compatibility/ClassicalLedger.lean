/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Accounting
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Trace

/-! # Independent native arithmetic allowance for the actual compatibility stage -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

/-- Actual width-indexed division and subsequent narrowing appear as two distinct events. -/
def reductionEvents (N : Nat) : List (Resource.Event (model N)) :=
  [.classicalOperation (.divRem (modulusBits N) (arithmeticBits N + 1)),
    .classicalOperation (.wordResize (arithmeticBits N + 1) (modulusBits N))]

/-- An independent ledger for the original quantum stage and all its paid classical operands. -/
def normalizedStageEvents (N : Nat) : ResourcePool (model N) :=
  ConstantWord.envelope (model N) (arithmeticBits N + 1) +
    (ResourcePool.ofList (reductionEvents N) + stageEventBudget N)

/-- Arbitrary durations follow the exact serial additions before the original stage. -/
def normalizedStageDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  (arithmeticBits N + 1) *
      (duration (ConstantWord.shiftEvent (model N) (arithmeticBits N + 1)) +
        duration (ConstantWord.incrementEvent (model N) (arithmeticBits N + 1))) +
    (((reductionEvents N).map duration).sum + stageDuration N duration)

private lemma normalizedStageBody_accounted {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (duration : Resource.Event (model N) → Nat)
    (path : (normalizedStageBody cells wires parameter).Path) :
    (normalizedStageBody cells wires parameter).resourcePool path ≤ normalizedStageEvents N ∧
      (normalizedStageBody cells wires parameter).depth duration path ≤
        normalizedStageDuration N duration := by
  let first := ConstantWord.circuit (model := model N) (modulusCell cells) N
  let middle := normalizeGenerator (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells)
  let last := scopedStage wires (modulusInput cells) (normalizedInput cells parameter)
  have reduction : middle.eventTrace path.2.1 = reductionEvents N := by
    rfl
  have reductionDepth : middle.depth duration path.2.1 =
      ((reductionEvents N).map duration).sum := by
    change duration (.classicalOperation (.divRem (modulusBits N) (arithmeticBits N + 1))) +
      duration (.classicalOperation (.wordResize (arithmeticBits N + 1) (modulusBits N))) = _
    simp only [reductionEvents, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have tail := scopedStage_accounted wires (modulusInput cells)
    (normalizedInput cells parameter) duration path.2.2
  constructor
  · change ResourcePool.ofList
      (first.eventTrace path.1 ++ (middle.eventTrace path.2.1 ++ last.eventTrace path.2.2)) ≤ _
    rw [reduction, ResourcePool.ofList_append, ResourcePool.ofList_append]
    exact add_le_add (ConstantWord.constantWord_pool_le (model := model N) (modulusCell cells)
      N path.1) (add_le_add le_rfl tail.1)
  · change first.depth duration path.1 + (middle.depth duration path.2.1 +
      last.depth duration path.2.2) ≤ _
    rw [reductionDepth]
    exact Nat.add_le_add (ConstantWord.constantWord_depth_le (model := model N)
      (modulusCell cells) N duration path.1) (Nat.add_le_add_left tail.2 _)

/-- Every syntactic path pays the added native operations before the original quantum stage. -/
lemma normalizedStage_accounted {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (duration : Resource.Event (model N) → Nat)
    (path : (normalizedStage wires parameter).Path) :
    (normalizedStage wires parameter).resourcePool path ≤ normalizedStageEvents N ∧
      (normalizedStage wires parameter).depth duration path ≤ normalizedStageDuration N duration :=
  withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N)
    (fun cells _ lift _ same _ => normalizedStageBody cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))
    (fun _ _ code => ∀ actual : code.Path, code.resourcePool actual ≤ normalizedStageEvents N ∧
      code.depth duration actual ≤ normalizedStageDuration N duration)
    (fun _ _ _ _ _ _ innerBounds => innerBounds)
    (fun cells _ lift _ same _ => normalizedStageBody_accounted cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter)
      duration) path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
