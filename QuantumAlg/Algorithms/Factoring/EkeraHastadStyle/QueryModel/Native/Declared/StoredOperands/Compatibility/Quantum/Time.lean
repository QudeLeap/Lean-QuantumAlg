/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Time

/-! # Exact original quantum time after actual paid classical normalization -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

private lemma constantLoad_quantumTime {ctx : RuntimeCtx .quantum} {N : Nat}
    (output : CWriteRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (path : (ConstantWord.circuit (model := model N) output N).Path) :
    (ConstantWord.circuit (model := model N) output N).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [Circuit.quantumTime, ConstantWord.shiftEvent, ConstantWord.incrementEvent,
    Resource.Event.quantumDuration, Nat.zero_add, Nat.mul_zero] using
    ConstantWord.constantWord_depth_le (model := model N) output N
      Resource.Event.quantumDuration path

private lemma normalizedStageBody_quantumTime {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (path : (normalizedStageBody cells wires parameter).Path) :
    (normalizedStageBody cells wires parameter).quantumTime path = stageQuantumTime N := by
  rcases path with ⟨constant, ⟨divider, narrower⟩, paid⟩
  unfold normalizedStageBody normalizeGenerator
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq,
    constantLoad_quantumTime, scopedStage_quantumTime]
  simp only [BitWord.instruction, Circuit.quantumTime_classical, Nat.zero_add]

/-- All actual syntactic paths retain the fixed original preparer, group call, and readout time. -/
lemma normalizedStage_quantumTime {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (path : (normalizedStage wires parameter).Path) :
    (normalizedStage wires parameter).quantumTime path = stageQuantumTime N := by
  have exactTime := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N)
    (fun cells _ lift _ same _ => normalizedStageBody cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))
    (fun _ _ code => ∀ actual : code.Path, code.quantumTime actual = stageQuantumTime N)
    (fun _ _ _ _ _ _ innerTime => innerTime)
    (fun cells _ lift _ same _ => normalizedStageBody_quantumTime cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))
  exact exactTime path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
