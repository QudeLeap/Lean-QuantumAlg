/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation

/-!
# Lexical operands for the original-width paid short-DLP stage

The caller retains its original context. The real stage allocates the four
typed words required by target preparation on the existing quantum bank.
Every word allocation is released after the actual original-width stage.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace

noncomputable section

/-- The four paid target-preparation roles at their actual native widths. -/
abbrev operandShapes (N : Nat) : List CShape :=
  [.unsignedWord (arithmeticBits N),
    .unsignedWord (arithmeticBits N + 1),
    .canonicalResidue (arithmeticBits N),
    .unsignedWord (arithmeticBits N)]

private def operandIndex (N : Nat) : StoredTarget.OperandCell → Fin (operandShapes N).length
  | .generator => 0
  | .exponent => 1
  | .encoding => 2
  | .target => 3

private lemma operandIndex_injective (N : Nat) : Function.Injective (operandIndex N) := by
  intro first second same
  have values := congrArg Fin.val same
  cases first <;> cases second <;> simp [operandIndex, operandShapes] at values ⊢

/-- Convert the live allocator slots into the existing target-preparation interface. -/
def targetCells {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (operandShapes N)) : StoredTarget.Cells ctx N where
  generator := (ClassicalWorkspace.cellAt cells (operandIndex N .generator)).ref
  exponent := (ClassicalWorkspace.cellAt cells (operandIndex N .exponent)).ref
  encodedGenerator := (ClassicalWorkspace.cellAt cells (operandIndex N .encoding)).ref
  target := (ClassicalWorkspace.cellAt cells (operandIndex N .target)).ref

private lemma targetCells_key {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (operandShapes N)) (which : StoredTarget.OperandCell) :
    StoredTarget.operandKey (targetCells cells) which =
      (ClassicalWorkspace.cellAt cells (operandIndex N which)).ref.key := by
  cases which <;> rfl

/-- Each original target-preparation role owns one distinct working cell. -/
lemma targetCells_distinct {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (operandShapes N)) (distinct : cells.Distinct) :
    Function.Injective (StoredTarget.operandKey (targetCells cells)) := by
  intro first second same
  rw [targetCells_key, targetCells_key] at same
  exact operandIndex_injective N (workspaceCells_cellAt_key_injective cells distinct same)

/-- The allocated words avoid the actual caller modulus, parameter and all other reads. -/
lemma targetCells_avoid {outer inner : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells inner (operandShapes N)) (lift : Transport outer inner)
    (separated : cells.TransportSeparated lift) {shape : CShape}
    (input : CInputRef outer shape) (which : StoredTarget.OperandCell) :
    StoredTarget.operandKey (targetCells cells) which ∉ (lift.liftInput input).storageKeys := by
  rw [targetCells_key]
  exact Cells.workspaceCells_cellAt_transport_avoids cells lift separated input
    (operandIndex N which)

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N))

/-- The actual continuation uses the original wires and the lifted caller operands. -/
def scopedBody {inner : RuntimeCtx .quantum}
    (cells : Cells inner (operandShapes N)) (lift : Transport ctx inner)
    (sameWires : ctx.quantumWires = inner.quantumWires) : Circuit (model N) inner inner :=
  paidStage (wires.trans (quantumLayout_wires_of_quantumWires sameWires))
    (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells)

/-- The original-width stage owns and releases exactly its four operand cells. -/
def scopedStage : Circuit (model N) ctx ctx :=
  withCellsWithQuantumWires (model := model N) ctx (operandShapes N)
    (fun cells _ lift _ sameWires _ => scopedBody wires modulus parameter cells lift sameWires)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
