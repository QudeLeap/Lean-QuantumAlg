/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space
import all QuantumAlg.Core.Execution.Trace.Composition

/-!
# Actual live-space bounds with the complete original quantum wire record

Every allocated shape contributes its complete classical encoding while the
body runs. Entry and exit also visit the caller context. The body may allocate
further resources, accounted for by an independent additional space budget.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

private lemma withCellsWithQuantumWiresFrom_peak_le {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx)
    (same : outer.quantumWires = ctx.quantumWires) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (projection : RuntimeCtx model.kind → SpacePool model.kind)
    (workspaceSpace : ∀ (inner : RuntimeCtx model.kind) (key : StorageKey)
      (shape : CShape) (fresh : key ∉ inner.keys),
      projection (inner.addWorkspace key shape fresh) = SpacePool.ofShape shape + projection inner)
    (additional : SpacePool model.kind)
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (path : (body cells distinct innerTransport separated innerSame extension).Path),
      Circuit.peak projection
        ((body cells distinct innerTransport separated innerSame extension).visitedContexts path) ≤
        additional + projection inner)
    (path : (withCellsWithQuantumWiresFrom transport same shapes body).Path) :
    Circuit.peak projection
      ((withCellsWithQuantumWiresFrom transport same shapes body).visitedContexts path) ≤
      (shapes.map SpacePool.ofShape).sum + additional + projection ctx := by
  induction shapes generalizing ctx additional with
  | nil =>
      simpa only [withCellsWithQuantumWiresFrom, List.map_nil, List.sum_nil, zero_add]
        using bodyBound _ _ _ _ _ (WorkspacePrefix.refl ctx) path
  | cons shape shapes inductionHypothesis =>
      dsimp only [withCellsWithQuantumWiresFrom] at path ⊢
      refine (inductionHypothesis transport same _
        (SpacePool.ofShape shape + additional) ?_ path).trans ?_
      · intro inner cells distinct innerTransport separated innerSame extension selected
        rw [peak_workspace]
        refine SpacePool.max_le (le_add_of_nonneg_left zero_le) ?_
        have inside := bodyBound _ _ _ _ _
          (extension.underWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh)
          selected
        simpa only [workspaceSpace, add_assoc, add_left_comm, add_comm] using inside
      · exact le_of_eq (by simp only [List.map_cons, List.sum_cons]; ac_rfl)

/-- Any live-space projection satisfying the workspace law inherits the actual scoped peak bound. -/
lemma withCellsWithQuantumWiresFrom_peak_bound {model : ExecutionModel}
    {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx)
    (same : outer.quantumWires = ctx.quantumWires) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (projection : RuntimeCtx model.kind → SpacePool model.kind)
    (workspaceSpace : ∀ (inner : RuntimeCtx model.kind) (key : StorageKey)
      (shape : CShape) (fresh : key ∉ inner.keys),
      projection (inner.addWorkspace key shape fresh) = SpacePool.ofShape shape + projection inner)
    (additional : SpacePool model.kind)
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (path : (body cells distinct innerTransport separated innerSame extension).Path),
      Circuit.peak projection
        ((body cells distinct innerTransport separated innerSame extension).visitedContexts path) ≤
        additional + projection inner)
    (path : (withCellsWithQuantumWiresFrom transport same shapes body).Path) :
    Circuit.peak projection
      ((withCellsWithQuantumWiresFrom transport same shapes body).visitedContexts path) ≤
      (shapes.map SpacePool.ofShape).sum + additional + projection ctx :=
  withCellsWithQuantumWiresFrom_peak_le transport same shapes body projection
    workspaceSpace additional bodyBound path

variable {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx)
    (same : outer.quantumWires = ctx.quantumWires) (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
        outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (additional : SpacePool model.kind)

/-- Resident peak includes all actual allocated shapes and the body's independent extra budget. -/
lemma withCellsWithQuantumWiresFrom_resident_le
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (path : (body cells distinct innerTransport separated innerSame extension).Path),
      (body cells distinct innerTransport separated innerSame extension).peakResidentSpace path ≤
        additional + inner.residentSpace)
    (path : (withCellsWithQuantumWiresFrom transport same shapes body).Path) :
    (withCellsWithQuantumWiresFrom transport same shapes body).peakResidentSpace path ≤
      (shapes.map SpacePool.ofShape).sum + additional + ctx.residentSpace :=
  withCellsWithQuantumWiresFrom_peak_le transport same shapes body RuntimeCtx.residentSpace
    RuntimeCtx.residentSpace_addWorkspace additional bodyBound path

/-- Auxiliary peak charges each live workspace cell together with the body's extra allocation. -/
lemma withCellsWithQuantumWiresFrom_auxiliary_le
    (bodyBound : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner)
      (path : (body cells distinct innerTransport separated innerSame extension).Path),
      (body cells distinct innerTransport separated innerSame extension).peakAuxiliarySpace path ≤
        additional + inner.auxiliarySpace)
    (path : (withCellsWithQuantumWiresFrom transport same shapes body).Path) :
    (withCellsWithQuantumWiresFrom transport same shapes body).peakAuxiliarySpace path ≤
      (shapes.map SpacePool.ofShape).sum + additional + ctx.auxiliarySpace :=
  withCellsWithQuantumWiresFrom_peak_le transport same shapes body RuntimeCtx.auxiliarySpace
    RuntimeCtx.auxiliarySpace_addWorkspace additional bodyBound path

end QuantumAlg.Execution.ClassicalWorkspace
