/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord

/-! # The same physical label survives the actual lexical workspace pushes -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open ClassicalWorkspace

noncomputable section

variable {outer ctx : RuntimeCtx .quantum}
  (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)

private lemma terminal_workspace_layout_wires :
    (shapes : List CShape) →
      ctx.quantumLayout.wires = (terminalFrameFrom transport same shapes).1.quantumLayout.wires
  | [] => rfl
  | _ :: tail => terminal_workspace_layout_wires tail

private lemma terminal_workspace_basis_lift {wires : Nat} (layout : QuantumLayout wires)
    (inputWires : layout.wires = ctx.quantumLayout.wires)
    (Reference : Register) (shapes : List CShape)
    (localBasis : layout.Basis) (reference : Reference.Index) :
    let terminal := (terminalFrameFrom transport same shapes).1
    let terminalWires := inputWires.trans (terminal_workspace_layout_wires transport same shapes)
    terminalWorkspaceBasis transport same Reference shapes
        (basisOfEqualWires layout ctx.quantumLayout inputWires localBasis, reference) =
      (basisOfEqualWires layout terminal.quantumLayout terminalWires localBasis, reference) := by
  induction shapes with
  | nil => rfl
  | cons shape tail ih =>
      exact ih

private lemma terminal_workspace_basis_lift_to {wires : Nat} (layout : QuantumLayout wires)
    (inputWires : layout.wires = ctx.quantumLayout.wires)
    (Reference : Register) (shapes : List CShape)
    (outputWires : layout.wires = (terminalFrameFrom transport same shapes).1.quantumLayout.wires)
    (localBasis : layout.Basis) (reference : Reference.Index) :
    terminalWorkspaceBasis transport same Reference shapes
        (basisOfEqualWires layout ctx.quantumLayout inputWires localBasis, reference) =
      (basisOfEqualWires layout (terminalFrameFrom transport same shapes).1.quantumLayout
        outputWires localBasis, reference) :=
  terminal_workspace_basis_lift transport same layout inputWires Reference shapes
    localBasis reference

private lemma two_workspace_basis_lifts {wires : Nat} (layout : QuantumLayout wires)
    (Reference : Register) (first second : List CShape)
    (input : layout.wires = ctx.quantumLayout.wires)
    (output :
      let middle := (terminalFrameFrom (Transport.id ctx) rfl first).1
      let terminal := (terminalFrameFrom (Transport.id middle) rfl second).1
      layout.wires = terminal.quantumLayout.wires)
    (basis : layout.Basis) (reference : Reference.Index) :
    let middle := (terminalFrameFrom (Transport.id ctx) rfl first).1
    let terminal := (terminalFrameFrom (Transport.id middle) rfl second).1
    terminalWorkspaceBasis (Transport.id middle) rfl Reference second
        (terminalWorkspaceBasis (Transport.id ctx) rfl Reference first
          (basisOfEqualWires layout ctx.quantumLayout input basis, reference)) =
      (basisOfEqualWires layout terminal.quantumLayout output basis, reference) := by
  intro middle terminal
  have carried := terminal_workspace_basis_lift (Transport.id ctx) rfl layout input
    Reference first basis reference
  have same := input.trans (terminal_workspace_layout_wires (Transport.id ctx) rfl first)
  have placed := terminal_workspace_basis_lift_to (Transport.id middle) rfl layout same
    Reference second output basis reference
  exact (congrArg (terminalWorkspaceBasis (Transport.id middle) rfl Reference second)
    carried).trans placed

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
