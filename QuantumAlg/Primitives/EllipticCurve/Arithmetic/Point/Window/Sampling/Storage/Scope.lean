/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum

/-!
# One actual feedback scope for shared and separate masks

The same lexical allocator supplies every feedback cell, caller separation,
the complete ordered quantum wires and the actual workspace prefix. Query
and reset masks are independently exposed without requiring distinctness in
the equal-width shared instance.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

namespace Storage

open Execution ClassicalWorkspace

/-- All live feedback destinations avoid every structurally transported original input. -/
structure CallerFree {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {queryWidth resetWidth parityCount : Nat}
    (frame : Frame inner queryWidth resetWidth parityCount)
    (transport : Transport outer inner) : Prop where
  output : ∀ index {shape : CShape} (input : CInputRef outer shape),
    (frame.output index).key ∉ (transport.liftInput input).storageKeys
  queryMask : ∀ {shape : CShape} (input : CInputRef outer shape),
    frame.queryMask.key ∉ (transport.liftInput input).storageKeys
  resetMask : ∀ {shape : CShape} (input : CInputRef outer shape),
    frame.resetMask.key ∉ (transport.liftInput input).storageKeys
  parity : ∀ index {shape : CShape} (input : CInputRef outer shape),
    (frame.parity index).key ∉ (transport.liftInput input).storageKeys
  temporary : ∀ {shape : CShape} (input : CInputRef outer shape),
    frame.temporary.key ∉ (transport.liftInput input).storageKeys

/-- The reset-mask separation is the original packed-feedback separation law. -/
lemma CallerFree.mask {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {queryWidth resetWidth parityCount : Nat}
    {frame : Frame inner queryWidth resetWidth parityCount} {transport : Transport outer inner}
    (free : CallerFree frame transport) {shape : CShape} (input : CInputRef outer shape) :
    frame.mask.key ∉ (transport.liftInput input).storageKeys := free.resetMask input

private lemma refAt_free {kind : ProblemKind} {outer inner : RuntimeCtx kind} {count : Nat}
    (shape : Fin count → CShape) (cells : Cells inner (List.ofFn shape))
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (index : Fin count) {observed : CShape} (input : CInputRef outer observed) :
    (refAt shape cells index).key ∉ (transport.liftInput input).storageKeys := by
  rw [refAt_key]
  exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
    (workspaceCells_cellAt_key_mem_keys cells (listedIndex shape index)) input

/-- Fresh allocation proves both mask obligations, including their shared-cell instance. -/
lemma ofCells_callerFree {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {queryWidth resetWidth parityCount : Nat} (layout : MaskLayout queryWidth resetWidth)
    (cells : Cells inner (shapes layout parityCount)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport) :
    CallerFree (Frame.ofCells layout cells distinct) transport := by
  constructor
  · intro index shape input
    simp only [Frame.ofCells, Frame.outputOfCells, castWrite_key]
    exact refAt_free (cellShape layout parityCount) cells transport separated _ input
  · intro shape input
    cases layout with
    | shared =>
        simp only [Frame.ofCells, Frame.queryMaskOfCells, Frame.resetMaskOfCells, castWrite_key]
        exact refAt_free (cellShape (.shared queryWidth) parityCount)
          cells transport separated _ input
    | split resetWidth =>
        simp only [Frame.ofCells, Frame.queryMaskOfCells, castWrite_key]
        exact refAt_free (cellShape (.split queryWidth resetWidth) parityCount)
          cells transport separated _ input
  · intro shape input
    simp only [Frame.ofCells, Frame.resetMaskOfCells, castWrite_key]
    exact refAt_free (cellShape layout parityCount) cells transport separated _ input
  · intro index shape input
    simp only [Frame.ofCells, Frame.parityOfCells, castWrite_key]
    exact refAt_free (cellShape layout parityCount) cells transport separated _ input
  · intro shape input
    simp only [Frame.ofCells, Frame.temporaryOfCells, castWrite_key]
    exact refAt_free (cellShape layout parityCount) cells transport separated _ input

/-- Allocate the chosen actual shape list once around the same fixed-context continuation. -/
def withFrame {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    {queryWidth resetWidth : Nat} (layout : MaskLayout queryWidth resetWidth) (parityCount : Nat)
    (body : ∀ {inner : RuntimeCtx model.kind} (transport : Transport ctx inner),
      ctx.quantumLayout.wires = inner.quantumLayout.wires → WorkspacePrefix ctx inner →
      (frame : Frame inner queryWidth resetWidth parityCount) → CallerFree frame transport →
      Circuit model inner inner) : Circuit model ctx ctx :=
  withCellsWithQuantumWires ctx (shapes layout parityCount)
    fun cells distinct transport separated same extension =>
      body transport (quantumLayout_wires_of_quantumWires same) extension
        (Frame.ofCells layout cells distinct)
        (ofCells_callerFree layout cells distinct transport separated)

/-- Real caller result cells are disjoint from both allocated masks and every finite outcome. -/
lemma caller_results_separate {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {queryWidth resetWidth parityCount resultCount : Nat}
    (transport : Transport outer inner) (frame : Frame inner queryWidth resetWidth parityCount)
    (free : CallerFree frame transport) (results : Fin resultCount → CWriteRef outer (.finite 2)) :
    (∀ bit position, (frame.output bit).key ≠ (transport.liftWrite (results position)).key) ∧
      (∀ position, frame.queryMask.key ≠ (transport.liftWrite (results position)).key) ∧
      (∀ position, frame.resetMask.key ≠ (transport.liftWrite (results position)).key) ∧
      (∀ bit position, (frame.parity bit).key ≠ (transport.liftWrite (results position)).key) ∧
      (∀ position, frame.temporary.key ≠ (transport.liftWrite (results position)).key) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro bit position
    simpa only [Transport.liftWrite_input, CInputRef.storageKeys, List.mem_singleton] using
      free.output bit (.storage (results position).toCStorageRef)
  · intro position
    simpa only [Transport.liftWrite_input, CInputRef.storageKeys, List.mem_singleton] using
      free.queryMask (.storage (results position).toCStorageRef)
  · intro position
    simpa only [Transport.liftWrite_input, CInputRef.storageKeys, List.mem_singleton] using
      free.resetMask (.storage (results position).toCStorageRef)
  · intro bit position
    simpa only [Transport.liftWrite_input, CInputRef.storageKeys, List.mem_singleton] using
      free.parity bit (.storage (results position).toCStorageRef)
  · intro position
    simpa only [Transport.liftWrite_input, CInputRef.storageKeys, List.mem_singleton] using
      free.temporary (.storage (results position).toCStorageRef)

end Storage

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
