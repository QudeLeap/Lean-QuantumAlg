/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reserve

/-! # The actual lexical workspace source adds its initialized cells to the same pure record -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

noncomputable section

open ClassicalWorkspace

attribute [local instance] Classical.decEq

variable {kind : ProblemKind} {outer ctx : RuntimeCtx kind}
  (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)

private def terminalWorkspaceStore :
    (shapes : List CShape) → Store ctx → Store (terminalFrameFrom transport same shapes).1
  | [], store => store
  | shape :: shapes, store =>
      let previous := terminalFrameFrom transport same shapes
      (terminalWorkspaceStore shapes store).pushWorkspace previous.1.canonicalFreshKey shape
        previous.1.canonicalFreshKey_fresh

private def terminalWorkspaceBasis (Reference : Register) :
    (shapes : List CShape) → (ctx.register.prod Reference).Index →
      ((terminalFrameFrom transport same shapes).1.register.prod Reference).Index
  | [], basis => basis
  | _ :: shapes, basis => terminalWorkspaceBasis Reference shapes basis

private lemma terminal_workspace_pure_record (Reference : Register)
    {History : Type} [Fintype History] (shapes : List CShape)
    (original : Store ctx × History) (basis : (ctx.register.prod Reference).Index) :
    terminalStateFrom transport same Reference shapes
        (MeasurementCells.retainedSingleton original
          (DensityOperator.ofPure (NormalizedVector.ket basis))) =
      MeasurementCells.retainedSingleton
        (terminalWorkspaceStore transport same shapes original.1, original.2)
        (DensityOperator.ofPure
          (NormalizedVector.ket
            (terminalWorkspaceBasis transport same Reference shapes basis))) := by
  induction shapes with
  | nil => rfl
  | cons shape rest ih =>
      simp only [terminalStateFrom, terminalWorkspaceStore, terminalWorkspaceBasis]
      rw [ih, State.state_pushWorkspace_as_mapClassical]
      let previous := terminalFrameFrom transport same rest
      let key := previous.1.canonicalFreshKey
      let fresh := previous.1.canonicalFreshKey_fresh
      let pushed (entry : Store previous.1 × History) :
          Store (previous.1.addWorkspace key shape fresh) × History :=
        (entry.1.pushWorkspace key shape fresh, entry.2)
      let prior : Store previous.1 × History :=
        (terminalWorkspaceStore transport same rest original.1, original.2)
      let vector := NormalizedVector.ket (terminalWorkspaceBasis transport same Reference rest
        basis)
      exact MeasurementCells.map_retained_singleton prior (DensityOperator.ofPure vector) pushed

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
