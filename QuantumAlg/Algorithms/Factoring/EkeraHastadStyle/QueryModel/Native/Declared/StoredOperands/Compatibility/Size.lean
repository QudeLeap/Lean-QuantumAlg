/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size

/-! # Static independent size of the original normalized query and its actual workspaces -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

/-- The preparer/readout sizes and fixed native operand costs bound the complete syntax. -/
def normalizedStageSize (N : Nat) : Nat :=
  22 * (arithmeticBits N + 1) + 41 + (canonicalPrep N).size + (canonicalReadout N).size

private lemma normalizedStageBody_size {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N)) :
    (normalizedStageBody cells wires parameter).size =
      22 * (arithmeticBits N + 1) + 38 + (canonicalPrep N).size + (canonicalReadout N).size := by
  unfold normalizedStageBody
  simp only [Circuit.circuit_seq_size, ConstantWord.constantWord_size, normalizeGenerator_size,
    scopedStage_size]
  omega

/-- Every real literal native instruction and all seven workspace nodes are counted. -/
lemma normalizedStage_size {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N)) :
    (normalizedStage wires parameter).size = normalizedStageSize N := by
  let amount := 22 * (arithmeticBits N + 1) + 38 +
    (canonicalPrep N).size + (canonicalReadout N).size
  have exactSize := withCellsWithQuantumWiresFrom_size (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N) amount
    (fun cells _ lift _ same _ => normalizedStageBody cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter))
    (fun {_} cells _ lift _ same _ =>
      normalizedStageBody_size cells (wires.trans (quantumLayout_wires_of_quantumWires same))
        (lift.liftInput parameter))
  change (normalizedStage wires parameter).size = 3 + amount at exactSize
  unfold normalizedStageSize
  unfold amount at exactSize
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
