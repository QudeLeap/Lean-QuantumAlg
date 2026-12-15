/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Partition
import all QuantumAlg.Core.Base.Accounting.Context.LayoutView
import Mathlib.Data.List.OfFn

/-!
# Complete physical and classical transport to the correction blocks

The grouped context has exactly the original measured keys, roles and shapes
in their original order. Every supplied system retains its complete wire
record and supplied role. These equalities justify a physical grouping view;
no arbitrary basis change, copied result or ownership conversion is supplied.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution

noncomputable section

private lemma flatten_map {α β : Type} (xs : List α) (f : α → List β) :
    (xs.map f).flatten = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private lemma ofFn_product {α : Type} (count arity : Nat) (f : Fin (count * arity) → α) :
    List.ofFn f = (blocks count).flatMap
      (fun block => List.ofFn fun side : Fin arity => f (finProdFinEquiv (block, side))) := by
  rw [List.ofFn_mul]
  rw [← flatten_map]
  change _ = ((List.ofFn id).map _).flatten
  rw [List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext block
  apply congrArg List.ofFn
  funext side
  apply congrArg f
  apply Fin.ext
  change block.val * arity + side.val = side.val + arity * block.val
  ac_rfl

private lemma measured_cells (ctx : RuntimeCtx .quantum) (dimension : ℕ+) (count : Nat) :
    ContextRoleProjection.cells (MeasurementCells.context ctx dimension count).entries =
      (List.ofFn fun index : Fin count =>
        ((MeasurementCells.reference ctx dimension count index).key,
          (MeasurementCells.reference ctx dimension count index).role, .finite dimension)) ++
        ContextRoleProjection.cells ctx.entries := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.ofFn_succ]
      change _ :: ContextRoleProjection.cells
          (MeasurementCells.context ctx dimension count).entries = _ :: _
      rw [ih]
      rfl

private lemma measured_roles (ctx : RuntimeCtx .quantum) (dimension : ℕ+) (count : Nat) :
    ContextRoleProjection.wires (MeasurementCells.context ctx dimension count).entries =
      ContextRoleProjection.wires ctx.entries := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

private lemma block_cells (count : Nat) (block : Fin count) :
    ContextRoleProjection.cells (Block.context count block).entries =
      List.ofFn (fun side : Fin 2 =>
        ((Block.cell count block side).key, (Block.cell count block side).role, .finite 2)) := by
  simp only [Block.context, RuntimeCtx.ofEntries, Block.entries, ContextRoleProjection.cells,
    List.flatMap_cons, List.flatMap_nil, RuntimeEntry.classicalCells, List.append_nil,
    List.singleton_append, List.ofFn_succ, List.ofFn_zero]
  rw [show (0 : Fin 1).succ = (1 : Fin 2) from by decide]

/-- Every original result cell keeps its exact ordered key, storage role and finite shape. -/
lemma context_cells (count : Nat) :
    ContextRoleProjection.cells (Parallel.context count).entries =
      ContextRoleProjection.cells (context count).entries := by
  rw [Parallel.context, measured_cells]
  have noCells : ContextRoleProjection.cells (quantumContext count).entries = [] := rfl
  rw [noCells]
  change (List.ofFn fun index : Fin (count * 2) =>
      ((resultCell count index).key, (resultCell count index).role, CShape.finite 2)) ++ [] = _
  rw [List.append_nil, ofFn_product]
  change _ = ((blocks count).flatMap (Block.entries count)).flatMap
    RuntimeEntry.classicalCells
  rw [List.flatMap_assoc]
  apply congrArg (List.flatMap · (blocks count))
  funext block
  exact (block_cells count block).symm

private lemma ofFn_cast {α : Type} {first second : Nat} (same : first = second)
    (f : Fin first → α) :
    List.ofFn f = List.ofFn (fun index : Fin second => f (Fin.cast same.symm index)) := by
  cases same
  rfl

private lemma layout_product (count : Nat) :
    (Parallel.layout count).wires =
      (blocks count).flatMap (fun block => (Block.layout count block).wires) := by
  have flat := ofFn_product count 3
    (fun index => (Parallel.layout count).wire (Fin.cast (width_eq count).symm index))
  have castOrder : (Parallel.layout count).wires =
      List.ofFn (fun index : Fin (count * 3) =>
        (Parallel.layout count).wire (Fin.cast (width_eq count).symm index)) := by
    exact ofFn_cast (width_eq count) (Parallel.layout count).wire
  exact castOrder.trans flat

/-- Every complete physical wire retains its supplied role and original ordered position. -/
lemma context_roles (count : Nat) :
    ContextRoleProjection.wires (Parallel.context count).entries =
      ContextRoleProjection.wires (context count).entries := by
  rw [Parallel.context, measured_roles]
  change (Parallel.layout count).wires.map (fun wire => (QuantumEntryRole.supplied, wire)) ++
    [] = _
  rw [List.append_nil, layout_product, List.map_flatMap]
  change _ = ((blocks count).flatMap (Block.entries count)).flatMap RuntimeEntry.roleWires
  rw [List.flatMap_assoc]
  apply congrArg (List.flatMap · (blocks count))
  funext block
  exact (Block.context_roles count block).symm

/-- Actual cell and complete supplied-wire projections certify the single grouping view. -/
lemma view (count : Nat) : QuantumLayoutView (Parallel.context count) (context count) :=
  ⟨context_cells count, context_roles count⟩

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
