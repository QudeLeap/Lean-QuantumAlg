/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Placement
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Time

/-!
# Independent accounting of lexical operand preparation

Four lexical allocations surround the actual original-width stage.
The classical modular power takes no quantum time. The chronological
physical gate and query times retain the original dependency order.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

private abbrev canonicalPrep (N : Nat) :=
  ShortDLP.DeclaredStage.prepare N (Native.parameters N)

private abbrev canonicalReadout (N : Nat) :=
  ShortDLP.DeclaredStage.readout N (Native.parameters N)

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N))

/-- Original stage timing from the actual fixed preparer, one query, and inverse QFT. -/
def stageQuantumTime (N : Nat) : Nat :=
  (DepthExpr.depthEval Resource.Event.quantumDuration
    ((canonicalPrep N).eventDepth BitWord.model .empty) + 1) +
    DepthExpr.depthEval Resource.Event.quantumDuration
      ((canonicalReadout N).eventDepth BitWord.model .empty)

private lemma paidStage_quantumTime (cells : StoredTarget.Cells ctx N)
    (path : (paidStage wires modulus parameter cells).Path) :
    (paidStage wires modulus parameter cells).quantumTime path = stageQuantumTime N := by
  rcases path with ⟨⟨first, paid⟩, last⟩
  unfold paidStage
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, paidQuery_quantumTime]
  change (DepthExpr.depthEval Resource.Event.quantumDuration
    ((preparationWord wires).eventDepth BitWord.model .empty) + 1) +
    DepthExpr.depthEval Resource.Event.quantumDuration
      ((readoutWord wires).eventDepth BitWord.model .empty) = _
  simp only [preparationWord, readoutWord, unitaryOfEqualWires_depth, stageQuantumTime]

/-- The four actual workspaces leave the original whole-stage quantum time exactly unchanged. -/
lemma scopedStage_quantumTime (path : (scopedStage wires modulus parameter).Path) :
    (scopedStage wires modulus parameter).quantumTime path = stageQuantumTime N := by
  have exactTime := withCellsWithQuantumWiresFrom_property (model := model N)
    (Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (fun _ _ code => ∀ actual : code.Path, code.quantumTime actual = stageQuantumTime N)
    (fun _ _ _ _ _ _ innerTime => innerTime)
    (fun cells _ lift _ same _ =>
      paidStage_quantumTime (wires.trans (quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells))
  exact exactTime path

private lemma paidStage_size (cells : StoredTarget.Cells ctx N) :
    (paidStage wires modulus parameter cells).size =
      18 * (arithmeticBits N + 1) + 28 + (canonicalPrep N).size + (canonicalReadout N).size := by
  unfold paidStage
  simp only [Circuit.circuit_seq_size, Circuit.circuit_unitary_size, paidQuery_size,
    preparationWord, readoutWord, unitaryOfEqualWires_size, canonicalPrep, canonicalReadout]
  omega

/-- Exact syntax accounting includes the actual modular power, query, and scope nodes. -/
lemma scopedStage_size :
    (scopedStage wires modulus parameter).size =
      18 * (arithmeticBits N + 1) + 32 + (canonicalPrep N).size + (canonicalReadout N).size := by
  let amount := 18 * (arithmeticBits N + 1) + 28 +
    (canonicalPrep N).size + (canonicalReadout N).size
  have exactSize := withCellsWithQuantumWiresFrom_size (model := model N)
    (Transport.id ctx) rfl (operandShapes N) amount
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (fun {_} cells _ lift _ same _ =>
      paidStage_size (wires.trans (quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells))
  change (scopedStage wires modulus parameter).size = 4 + amount at exactSize
  unfold amount at exactSize
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
