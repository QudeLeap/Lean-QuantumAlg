/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Actual feedback storage with shared or separate packed masks

Finite measurement outcomes, packed masks, parity bits and the temporary bit
are actual allocated cells. Equal-width queries and resets may share one mask;
separate masks occupy distinct cells. Every finite outcome belongs to the
reset-width family, with query views selecting actual members of that family.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

namespace Storage

open Execution ClassicalWorkspace

/-- A shared mask has equal widths; a split layout allocates both requested shapes. -/
inductive MaskLayout : Nat → Nat → Type
  | shared (width : Nat) : MaskLayout width width
  | split (queryWidth resetWidth : Nat) : MaskLayout queryWidth resetWidth

/-- Only a split layout needs an additional packed cell. -/
def MaskLayout.extra {queryWidth resetWidth : Nat} : MaskLayout queryWidth resetWidth → Nat
  | .shared _ => 0
  | .split _ _ => 1

/-- Every finite reset outcome, packed cell, parity bit and temporary bit is counted. -/
def cellCount {queryWidth resetWidth : Nat}
    (layout : MaskLayout queryWidth resetWidth) (parityCount : Nat) : Nat :=
  resetWidth + parityCount + 2 + layout.extra

/-- Split storage adds its query mask after the complete reset feedback layout. -/
def cellShape : {queryWidth resetWidth : Nat} →
    (layout : MaskLayout queryWidth resetWidth) → (parityCount : Nat) →
      Fin (cellCount layout parityCount) → CShape
  | _, _, .shared width, _parityCount, index =>
      if index.val < width then .finite 2
      else if index.val = width then .bits width else .bit
  | _, _, .split queryWidth resetWidth, parityCount, index =>
      if index.val < resetWidth then .finite 2
      else if index.val = resetWidth then .bits resetWidth
      else if index.val = resetWidth + parityCount + 2 then .bits queryWidth else .bit

/-- The declared order is the order consumed by the real lexical allocator. -/
def shapes {queryWidth resetWidth : Nat}
    (layout : MaskLayout queryWidth resetWidth) (parityCount : Nat) : List CShape :=
  List.ofFn (cellShape layout parityCount)

variable {queryWidth resetWidth : Nat} (layout : MaskLayout queryWidth resetWidth)

private def outputIndex (parityCount : Nat) (index : Fin resetWidth) :
    Fin (cellCount layout parityCount) := ⟨index.val, by unfold cellCount; omega⟩

private def maskIndex (parityCount : Nat) :
    Fin (cellCount layout parityCount) := ⟨resetWidth, by unfold cellCount; omega⟩

private def parityIndex (parityCount : Nat) (index : Fin parityCount) :
    Fin (cellCount layout parityCount) :=
  ⟨resetWidth + 1 + index.val, by unfold cellCount; omega⟩

private def temporaryIndex (parityCount : Nat) :
    Fin (cellCount layout parityCount) :=
  ⟨resetWidth + 1 + parityCount, by unfold cellCount; omega⟩

private def queryIndex (queryWidth resetWidth parityCount : Nat) :
    Fin (cellCount (.split queryWidth resetWidth) parityCount) :=
  ⟨resetWidth + parityCount + 2, by simp only [cellCount, MaskLayout.extra]; omega⟩

private def listedIndex {count : Nat} (shape : Fin count → CShape) (index : Fin count) :
    Fin (List.ofFn shape).length := Fin.cast (by simp) index

private lemma castCell_key {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {first second : CShape} (same : first = second) (cell : Cell ctx first) :
    (same ▸ cell).ref.key = cell.ref.key := by
  cases same
  rfl

private lemma refAt_key {kind : ProblemKind} {ctx : RuntimeCtx kind} {count : Nat}
    (shape : Fin count → CShape) (cells : Cells ctx (List.ofFn shape)) (index : Fin count) :
    (refAt shape cells index).key =
      (cellAt cells (listedIndex shape index)).ref.key := by
  dsimp only [refAt, cellAtOfFn, listedIndex]
  rw [castCell_key]

private lemma refAt_key_injective {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {count : Nat} (shape : Fin count → CShape) (cells : Cells ctx (List.ofFn shape))
    (distinct : cells.Distinct) :
    Function.Injective (fun index => (refAt shape cells index).key) := by
  intro first second same
  have indices := workspaceCells_cellAt_key_injective cells distinct
    ((refAt_key shape cells first).symm.trans (same.trans (refAt_key shape cells second)))
  have values := congrArg (fun index : Fin (List.ofFn shape).length => index.val) indices
  exact Fin.ext values

private def castWrite {kind : ProblemKind} {ctx : RuntimeCtx kind} {first second : CShape}
    (same : first = second) (ref : CWriteRef ctx first) : CWriteRef ctx second := same ▸ ref

private lemma castWrite_key {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {first second : CShape} (same : first = second) (ref : CWriteRef ctx first) :
    (castWrite same ref).key = ref.key := by
  cases same
  rfl

/-- Typed references to all actually live feedback cells, without initial-value assumptions. -/
structure Frame {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (queryWidth resetWidth parityCount : Nat) where
  output : Fin resetWidth → CWriteRef ctx (.finite 2)
  queryMask : CWriteRef ctx (.bits queryWidth)
  resetMask : CWriteRef ctx (.bits resetWidth)
  parity : Fin parityCount → CWriteRef ctx .bit
  temporary : CWriteRef ctx .bit
  outputDistinct : Function.Injective (fun index => (output index).key)
  parityDistinct : Function.Injective (fun index => (parity index).key)
  temporaryDifferent : ∀ index, (parity index).key ≠ temporary.key

namespace Frame

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {parityCount : Nat}

/-- The reset mask is the packed measurement result consumed by the reset program. -/
abbrev mask (frame : Frame ctx queryWidth resetWidth parityCount) := frame.resetMask

private def outputOfCells (cells : Cells ctx (shapes layout parityCount))
    (index : Fin resetWidth) : CWriteRef ctx (.finite 2) :=
  castWrite (by cases layout <;> exact ite_eq_left index.isLt)
    (refAt (cellShape layout parityCount) cells (outputIndex layout parityCount index))

private def resetMaskOfCells (cells : Cells ctx (shapes layout parityCount)) :
    CWriteRef ctx (.bits resetWidth) :=
  castWrite (by cases layout <;> simp [cellShape, maskIndex])
    (refAt (cellShape layout parityCount) cells (maskIndex layout parityCount))

private def queryMaskOfCells : {queryWidth resetWidth : Nat} →
    (layout : MaskLayout queryWidth resetWidth) →
      Cells ctx (shapes layout parityCount) → CWriteRef ctx (.bits queryWidth)
  | _, _, .shared width, cells => resetMaskOfCells (.shared width) cells
  | _, _, .split queryWidth resetWidth, cells =>
      castWrite (by simp only [cellShape, queryIndex]; split_ifs <;> first | rfl | omega)
        (refAt (cellShape (.split queryWidth resetWidth) parityCount) cells
          (queryIndex queryWidth resetWidth parityCount))

private def parityOfCells (cells : Cells ctx (shapes layout parityCount))
    (index : Fin parityCount) : CWriteRef ctx .bit :=
  castWrite (by
    cases layout with
    | shared =>
        change (if queryWidth + 1 + index.val < queryWidth then CShape.finite 2
          else if queryWidth + 1 + index.val = queryWidth then CShape.bits queryWidth
          else CShape.bit) = CShape.bit
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | split resetWidth =>
        change (if resetWidth + 1 + index.val < resetWidth then CShape.finite 2
          else if resetWidth + 1 + index.val = resetWidth then CShape.bits resetWidth
          else if resetWidth + 1 + index.val = resetWidth + parityCount + 2
            then CShape.bits queryWidth
          else CShape.bit) = CShape.bit
        have within := index.isLt
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    (refAt (cellShape layout parityCount) cells (parityIndex layout parityCount index))

private def temporaryOfCells (cells : Cells ctx (shapes layout parityCount)) :
    CWriteRef ctx .bit :=
  castWrite (by
    cases layout with
    | shared =>
        change (if queryWidth + 1 + parityCount < queryWidth then CShape.finite 2
          else if queryWidth + 1 + parityCount = queryWidth then CShape.bits queryWidth
          else CShape.bit) = CShape.bit
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | split resetWidth =>
        change (if resetWidth + 1 + parityCount < resetWidth then CShape.finite 2
          else if resetWidth + 1 + parityCount = resetWidth then CShape.bits resetWidth
          else if resetWidth + 1 + parityCount = resetWidth + parityCount + 2
            then CShape.bits queryWidth
          else CShape.bit) = CShape.bit
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
    (refAt (cellShape layout parityCount) cells (temporaryIndex layout parityCount))

/-- Every field reads the exact cell supplied by the real allocator. -/
def ofCells (cells : Cells ctx (shapes layout parityCount)) (distinct : cells.Distinct) :
    Frame ctx queryWidth resetWidth parityCount where
  output := outputOfCells layout cells
  queryMask := queryMaskOfCells layout cells
  resetMask := resetMaskOfCells layout cells
  parity := parityOfCells layout cells
  temporary := temporaryOfCells layout cells
  outputDistinct := by
    intro first second same
    simp only [outputOfCells, castWrite_key] at same
    have indices := refAt_key_injective (cellShape layout parityCount) cells distinct same
    have values := congrArg
      (fun index : Fin (cellCount layout parityCount) => index.val) indices
    exact Fin.ext values
  parityDistinct := by
    intro first second same
    simp only [parityOfCells, castWrite_key] at same
    have indices := refAt_key_injective (cellShape layout parityCount) cells distinct same
    have values := congrArg
      (fun index : Fin (cellCount layout parityCount) => index.val) indices
    apply Fin.ext
    change resetWidth + 1 + first.val = resetWidth + 1 + second.val at values
    omega
  temporaryDifferent := by
    intro index same
    simp only [parityOfCells, temporaryOfCells, castWrite_key] at same
    have indices := refAt_key_injective (cellShape layout parityCount) cells distinct same
    have values := congrArg
      (fun index : Fin (cellCount layout parityCount) => index.val) indices
    change resetWidth + 1 + index.val = resetWidth + 1 + parityCount at values
    have within := index.isLt
    omega

/-- Equal-width shared masks are the same reference, not merely equal values. -/
lemma ofCells_shared_masks {width : Nat}
    (cells : Cells ctx (shapes (.shared width) parityCount)) (distinct : cells.Distinct) :
    (ofCells (.shared width) cells distinct).queryMask =
      (ofCells (.shared width) cells distinct).resetMask := rfl

/-- Split masks occupy different keys even when their declared widths happen to agree. -/
lemma ofCells_split_masks
    (cells : Cells ctx (shapes (.split queryWidth resetWidth) parityCount))
    (distinct : cells.Distinct) :
    (ofCells (.split queryWidth resetWidth) cells distinct).queryMask.key ≠
      (ofCells (.split queryWidth resetWidth) cells distinct).resetMask.key := by
  intro same
  simp only [ofCells, queryMaskOfCells, resetMaskOfCells, castWrite_key] at same
  have indices := refAt_key_injective
    (cellShape (.split queryWidth resetWidth) parityCount) cells distinct same
  have values := congrArg
    (fun index : Fin (cellCount (.split queryWidth resetWidth) parityCount) => index.val) indices
  change resetWidth + parityCount + 2 = resetWidth at values
  omega

/-- A narrower query uses the same allocated finite-outcome cells by their true indices. -/
def queryOutput (frame : Frame ctx queryWidth resetWidth parityCount)
    (within : queryWidth ≤ resetWidth) (index : Fin queryWidth) : CWriteRef ctx (.finite 2) :=
  frame.output (Fin.castLE within index)

/-- The query view does not identify distinct measured outcomes. -/
lemma queryOutput_injective (frame : Frame ctx queryWidth resetWidth parityCount)
    (within : queryWidth ≤ resetWidth) :
    Function.Injective (fun index => (frame.queryOutput within index).key) := by
  intro first second same
  have actual := frame.outputDistinct same
  have values := congrArg (fun index : Fin resetWidth => index.val) actual
  exact Fin.ext values

end Frame

end Storage

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
