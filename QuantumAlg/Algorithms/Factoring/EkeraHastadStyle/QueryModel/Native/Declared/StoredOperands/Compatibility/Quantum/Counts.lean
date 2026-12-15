/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Accounting
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Paid
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Trace

/-! # Exact original quantum coordinates of the actual normalized stage -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

variable {N : Nat} (event : Resource.Event (model N))

/-- Native operations added by the paid compatibility representation do not emit this coordinate. -/
private abbrev NonClassical := ∀ coordinate, event ≠ .classicalOperation coordinate

private lemma classicalSingleton_count_zero (nonClassical : NonClassical event)
    (coordinate : (model N).ClassicalCoordinate) (count : Nat) :
    ResourcePool.count event (ResourcePool.singleton (.classicalOperation coordinate) count) = 0 :=
  ResourcePool.count_singleton_of_ne (nonClassical coordinate) count

private lemma paidSetup_count_zero {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)
    (nonClassical : NonClassical event)
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    ResourcePool.count event
      ((StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).resourcePool path) =
        0 := by
  have bound := Multiset.count_le_of_le event
    (paidSetup_resourcePool_le modulus parameter cells path)
  have classical : ResourcePool.count event (setupEventBudget N) = 0 := by
    simp only [setupEventBudget, setupPrefixEvents, Modular.NativePower.Runtime.eventEnvelope,
      Modular.NativePower.exponentEnvelope, Modular.NativePower.bitEnvelope,
      Modular.NativePower.multiplyEnvelope, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
      ResourcePool.count_add, ResourcePool.count_zero, ResourcePool.count_scale,
      classicalSingleton_count_zero event nonClassical, Nat.add_zero, Nat.mul_zero]
  exact Nat.eq_zero_of_le_zero (bound.trans_eq classical)

/-- The independent preexisting quantum ledger of the original complete unitary. -/
def originalUnitaryEvents (N : Nat) : ResourcePool (model N) :=
  (canonicalPrep N).eventCost BitWord.model .empty +
    (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
      (canonicalReadout N).eventCost BitWord.model .empty)

private lemma paidStage_count {ctx : RuntimeCtx .quantum}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)
    (nonClassical : NonClassical event)
    (path : (paidStage wires modulus parameter cells).Path) :
    ResourcePool.count event ((paidStage wires modulus parameter cells).resourcePool path) =
      ResourcePool.count event (originalUnitaryEvents N) := by
  rcases path with ⟨⟨_, prepared, called⟩, _⟩
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  have setupZero := paidSetup_count_zero event modulus parameter cells nonClassical prepared
  change ResourcePool.count event (ResourcePool.ofList
    (((preparationWord wires).eventTrace BitWord.model .empty ++
      (setup.eventTrace prepared ++
        (invoke wires (actualGenerator cells) (actualTarget cells)).eventTrace called)) ++
      (readoutWord wires).eventTrace BitWord.model .empty)) = _
  rw [invoke_eventTrace, ResourcePool.ofList_append, ResourcePool.ofList_append,
    ResourcePool.ofList_append, preparationWord, readoutWord,
    unitaryOfEqualWires_trace, unitaryOfEqualWires_trace]
  simp only [UnitaryCircuit.ofList_eventTrace_eq_eventCost, originalUnitaryEvents,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero, ResourcePool.count_add]
  change ResourcePool.count event ((canonicalPrep N).eventCost BitWord.model .empty) +
    (ResourcePool.count event (setup.resourcePool prepared) +
      ResourcePool.count event (ResourcePool.singleton (.oracle .groupOperation))) +
    ResourcePool.count event ((canonicalReadout N).eventCost BitWord.model .empty) = _
  rw [setupZero, Nat.zero_add, Nat.add_assoc]

/-- Every actual paid canonical path keeps all nonclassical original multiplicities. -/
lemma scopedStage_quantumCount {ctx : RuntimeCtx .quantum}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (nonClassical : NonClassical event)
    (path : (scopedStage wires modulus parameter).Path) :
    ResourcePool.count event ((scopedStage wires modulus parameter).resourcePool path) =
      ResourcePool.count event (originalUnitaryEvents N) := by
  have exactCount := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (fun _ _ code => ∀ actual : code.Path, ResourcePool.count event (code.resourcePool actual) =
      ResourcePool.count event (originalUnitaryEvents N))
    (fun _ _ _ _ _ _ innerCount => innerCount)
    (fun cells _ lift _ same _ => paidStage_count event
      (wires.trans (quantumLayout_wires_of_quantumWires same))
      (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells) nonClassical)
  exact exactCount path

private lemma constantLoad_count_zero {ctx : RuntimeCtx .quantum}
    (output : CWriteRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (nonClassical : NonClassical event)
    (path : (ConstantWord.circuit (model := model N) output N).Path) :
    ResourcePool.count event ((ConstantWord.circuit (model := model N) output N).resourcePool
      path) = 0 := by
  have bound := Multiset.count_le_of_le event
    (ConstantWord.constantWord_pool_le (model := model N) output N path)
  have classical : ResourcePool.count event
      (ConstantWord.envelope (model N) (arithmeticBits N + 1)) = 0 := by
    simp only [ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
      ConstantWord.incrementEvent, ResourcePool.count_scale, ResourcePool.count_add,
      classicalSingleton_count_zero event nonClassical, Nat.add_zero, Nat.mul_zero]
  exact Nat.eq_zero_of_le_zero (bound.trans_eq classical)

private lemma reduction_count_zero {ctx : RuntimeCtx .quantum}
    (raw : CInputRef ctx (.unsignedWord (modulusBits N)))
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (scratch : CWriteRef ctx (.product (.unsignedWord (modulusBits N))
      (.unsignedWord (arithmeticBits N + 1))))
    (output : CWriteRef ctx (.unsignedWord (modulusBits N))) (nonClassical : NonClassical event)
    (path : (normalizeGenerator (model := model N) raw modulus scratch output).Path) :
    ResourcePool.count event
      ((normalizeGenerator (model := model N) raw modulus scratch output).resourcePool path) =
        0 := by
  change ResourcePool.count event (ResourcePool.ofList
    [.classicalOperation (.divRem (modulusBits N) (arithmeticBits N + 1)),
      .classicalOperation (.wordResize (arithmeticBits N + 1) (modulusBits N))]) = _
  simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.count_add,
    classicalSingleton_count_zero event nonClassical, ResourcePool.count_zero, Nat.add_zero]

private lemma normalizedStageBody_count {ctx : RuntimeCtx .quantum}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N)) (nonClassical : NonClassical event)
    (path : (normalizedStageBody cells wires parameter).Path) :
    ResourcePool.count event ((normalizedStageBody cells wires parameter).resourcePool path) =
      ResourcePool.count event (originalUnitaryEvents N) := by
  let first := ConstantWord.circuit (model := model N) (modulusCell cells) N
  let middle := normalizeGenerator (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells)
  let last := scopedStage wires (modulusInput cells) (normalizedInput cells parameter)
  have firstZero := constantLoad_count_zero event (modulusCell cells) nonClassical path.1
  have middleZero : ResourcePool.count event (middle.resourcePool path.2.1) = 0 :=
    reduction_count_zero event (.first parameter) (modulusInput cells)
      (divisionCell cells) (generatorCell cells) nonClassical path.2.1
  have lastCount := scopedStage_quantumCount event wires (modulusInput cells)
    (normalizedInput cells parameter) nonClassical path.2.2
  let count := ResourcePool.count event (originalUnitaryEvents N)
  have eraseZeros : 0 + (0 + count) = count :=
    (Nat.zero_add (0 + count)).trans (Nat.zero_add count)
  exact (Circuit.resourcePool_count_seq first (middle.seq last) event path).trans
    ((congrArg₂ Nat.add firstZero
      ((Circuit.resourcePool_count_seq middle last event path.2).trans
        (congrArg₂ Nat.add middleZero lastCount))).trans eraseZeros)

/-- Normalizing any original input preserves every original quantum event on every real path. -/
lemma normalizedStage_quantumCount {ctx : RuntimeCtx .quantum}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N)) (nonClassical : NonClassical event)
    (path : (normalizedStage wires parameter).Path) :
    ResourcePool.count event ((normalizedStage wires parameter).resourcePool path) =
      ResourcePool.count event (originalUnitaryEvents N) := by
  have exactCount := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N)
    (fun cells _ lift _ same _ => normalizedStageBody cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))
    (fun _ _ code => ∀ actual : code.Path, ResourcePool.count event (code.resourcePool actual) =
      ResourcePool.count event (originalUnitaryEvents N))
    (fun _ _ _ _ _ _ innerCount => innerCount)
    (fun cells _ lift _ same _ => normalizedStageBody_count event cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter)
      nonClassical)
  exact exactCount path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
