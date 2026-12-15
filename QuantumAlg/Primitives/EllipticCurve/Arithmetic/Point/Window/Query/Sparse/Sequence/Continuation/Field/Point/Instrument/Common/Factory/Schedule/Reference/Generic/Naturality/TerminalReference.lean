/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Pop
import all QuantumAlg.Core.Execution.Instrument.Naturality

/-! # Untouched-reference operators through the actual terminal allocation fibers

The original tail-first workspace pushes and the full pop-record sums commute
with an untouched-reference operator. Every Store, hidden state and History
coordinate remains in the same actual fiber. These equations transport a
complete terminal block identity; they do not infer one from support alone.
-/

namespace QuantumAlg.Execution

noncomputable section

attribute [local instance] Classical.decEq

open scoped Matrix

/-- A constant matrix conjugation commutes with the full classical overwrite fiber sum. -/
private lemma mapClassicalBlocks_conjugate {C D : Type} [Fintype C] {R : Register}
    (update : C → D) (blocks : C → HilbertOperator R) (operator : HilbertOperator R) :
    mapClassicalBlocks update (fun original => operator * blocks original * operatorᴴ) =
      fun returned => operator * mapClassicalBlocks update blocks returned * operatorᴴ := by
  funext returned
  unfold mapClassicalBlocks
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro original _
  split_ifs <;> simp only [Matrix.mul_zero, Matrix.zero_mul]

namespace ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

/-- The actual terminal source retains covariance under every untouched-reference unitary. -/
private lemma terminalStateFrom_reference_unitary {kind : ProblemKind}
    {outer ctx : RuntimeCtx kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) (operator : UnitaryOperator Reference)
    (shapes : List CShape) {History : Type} [Fintype History]
    (state : State ctx Reference History) :
    terminalStateFrom transport same Reference shapes
        (state.applyUnitary (fun _ =>
          UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator)) =
      (terminalStateFrom transport same Reference shapes state).applyUnitary (fun _ =>
        UnitaryOperator.prodTensor
          (1 : UnitaryOperator (terminalFrameFrom transport same shapes).1.register) operator) := by
  induction shapes with
  | nil => rfl
  | cons shape shapes inductionHypothesis =>
      dsimp only [terminalStateFrom]
      rw [inductionHypothesis]
      dsimp only [State.pushWorkspace]
      exact classical_unitary _ _ _

/-- The exact dependent pop recursion retains the complete reference-conjugated matrices. -/
private lemma popTerminalCircuitBlocks_reference_unitary {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) (operator : UnitaryOperator Reference)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    {History : Type} [Fintype History]
    (matrices : CircuitBlocks (terminalCircuit transport same shapes body) Reference History) :
    popTerminalCircuitBlocks transport same Reference shapes body
        (fun original =>
          (UnitaryOperator.prodTensor
            (1 : UnitaryOperator (terminalFrameFrom transport same shapes).1.register) operator :
              HilbertOperator
                ((terminalFrameFrom transport same shapes).1.register.prod Reference)) *
          matrices original *
          (UnitaryOperator.prodTensor
            (1 : UnitaryOperator (terminalFrameFrom transport same shapes).1.register) operator :
              HilbertOperator
                ((terminalFrameFrom transport same shapes).1.register.prod Reference))ᴴ) =
      fun returned =>
        (UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator :
          HilbertOperator (ctx.register.prod Reference)) *
        popTerminalCircuitBlocks transport same Reference shapes body matrices returned *
        (UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator :
          HilbertOperator (ctx.register.prod Reference))ᴴ := by
  induction shapes generalizing ctx with
  | nil => rfl
  | cons shape shapes inductionHypothesis =>
      let previous := terminalFrameFrom transport same shapes
      let update :
          Store (previous.1.addWorkspace previous.1.canonicalFreshKey shape
            previous.1.canonicalFreshKey_fresh) ×
              (model.HiddenState ×
                (History × (terminalCircuit transport same (shape :: shapes) body).Path)) →
          Store previous.1 ×
            (model.HiddenState ×
              (History × (terminalCircuit transport same shapes
                (quantumCellBody shape body)).Path)) := fun entry =>
        (Store.popWorkspace previous.1.canonicalFreshKey shape
          previous.1.canonicalFreshKey_fresh entry.1, entry.2)
      exact (congrArg (fun blocks : CircuitBlocks
          (terminalCircuit transport same shapes (quantumCellBody shape body))
            Reference History =>
        popTerminalCircuitBlocks transport same Reference shapes
          (quantumCellBody shape body) blocks)
        (mapClassicalBlocks_conjugate (R := previous.1.register.prod Reference)
          update matrices
          (UnitaryOperator.prodTensor (1 : UnitaryOperator previous.1.register) operator :
            HilbertOperator (previous.1.register.prod Reference)))).trans
        (inductionHypothesis transport same (quantumCellBody shape body)
          (mapClassicalBlocks update matrices))

end ClassicalWorkspace.AllocationSource

end

end QuantumAlg.Execution
