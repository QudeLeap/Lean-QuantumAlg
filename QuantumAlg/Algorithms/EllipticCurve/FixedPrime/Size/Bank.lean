/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size.Bound
import QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical

/-! # Static size of two actual lexical scopes and their literal sequence -/

namespace QuantumAlg.Execution.ClassicalWorkspace

private abbrev AllocationScopeChild (model : ExecutionModel)
    (ctx : RuntimeCtx model.kind) (shapes : List CShape) :=
  ∀ {inside : RuntimeCtx model.kind},
    QuantumAllocationFrame ctx ctx inside shapes → Circuit model inside inside

private abbrev NestedAllocationScopeChild (model : ExecutionModel)
    (ctx : RuntimeCtx model.kind) (first second : List CShape) :=
  ∀ {middle inside : RuntimeCtx model.kind},
    QuantumAllocationFrame ctx ctx middle first →
    QuantumAllocationFrame middle middle inside second → Circuit model inside inside

private def allocated_table_then_scope {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {shapes : List CShape} (first : Circuit model ctx ctx)
    (next : AllocationScopeChild model ctx shapes) : Circuit model ctx ctx :=
  first.seq (withCellsWithQuantumWires (model := model) ctx shapes
    (fun cells distinct lift separated same extension =>
      next ⟨cells, distinct, lift, separated, same, extension⟩))

private def with_two_allocated_scopes {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (outer inner : List CShape) (first : AllocationScopeChild model ctx outer)
    (next : NestedAllocationScopeChild model ctx outer inner) : Circuit model ctx ctx :=
  withCellsWithQuantumWires (model := model) ctx outer
    (fun cells distinct lift separated same extension =>
      let frame : QuantumAllocationFrame ctx ctx _ outer :=
        ⟨cells, distinct, lift, separated, same, extension⟩
      allocated_table_then_scope (first frame) (fun inside => next frame inside))

private lemma allocated_table_then_scope_size_le
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {shapes : List CShape}
    (first : Circuit model ctx ctx) (next : AllocationScopeChild model ctx shapes)
    (firstLimit nextLimit : Nat) (before : first.size ≤ firstLimit)
    (after : ∀ {inside} (frame : QuantumAllocationFrame ctx ctx inside shapes),
      (next frame).size ≤ nextLimit) :
    (allocated_table_then_scope first next).size ≤ 1 + firstLimit + (shapes.length + nextLimit) :=
      by
  unfold allocated_table_then_scope withCellsWithQuantumWires
  rw [Circuit.circuit_seq_size]
  have scopeBound :=
    withCellsWithQuantumWiresFrom_size_le (Transport.id ctx) rfl shapes nextLimit
    (fun cells distinct lift separated same extension =>
      next ⟨cells, distinct, lift, separated, same, extension⟩) (by
    intro inside cells distinct lift separated same extension
    exact after ⟨cells, distinct, lift, separated, same, extension⟩)
  exact Nat.add_le_add (Nat.add_le_add_left before 1) scopeBound

private lemma with_two_allocated_scopes_size_le {model : ExecutionModel}
    (ctx : RuntimeCtx model.kind) (outer inner : List CShape)
    (first : AllocationScopeChild model ctx outer)
    (next : NestedAllocationScopeChild model ctx outer inner)
    (firstLimit nextLimit : Nat)
    (before : ∀ {middle} (frame : QuantumAllocationFrame ctx ctx middle outer),
      (first frame).size ≤ firstLimit)
    (after : ∀ {middle inside} (frame : QuantumAllocationFrame ctx ctx middle outer)
      (feedback : QuantumAllocationFrame middle middle inside inner), (next frame feedback).size ≤
        nextLimit) :
    (with_two_allocated_scopes ctx outer inner first next).size ≤
      outer.length + (1 + firstLimit + (inner.length + nextLimit)) := by
  unfold with_two_allocated_scopes withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_size_le
    (Transport.id ctx) rfl outer _ _ ?_
  intro middle cells distinct lift separated same extension
  let frame : QuantumAllocationFrame ctx ctx middle outer :=
    ⟨cells, distinct, lift, separated, same, extension⟩
  exact allocated_table_then_scope_size_le (first frame) (fun feedback => next frame feedback)
    firstLimit nextLimit (before frame) (fun feedback => after frame feedback)

end QuantumAlg.Execution.ClassicalWorkspace

/-! # Count both actual lexical scopes and the retained paid table within the scoped window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve.WindowTables
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Query.Sparse.Sequence
open Arithmetic.Point.Window Arithmetic.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData

noncomputable section

variable {outer : RuntimeCtx .quantum} {params : Arithmetic.Sparse.Parameters}
  {capacity rows high low : Nat}
  (data : BankScopeProgramData params capacity rows high low outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private abbrev scopedBankTableShapes (capacity high low : Nat) :=
  Outer.tableShapes capacity (2 ^ (high + low + 1))

private def scopedBankValueChild :
    AllocationScopeChild (Arithmetic.Point.Call.Control.model services) outer
      (scopedBankTableShapes capacity high low) :=
  fun table => (bankTableData (highRemaining := high) (lowWidth := low)
    data.frame data.row table).runtimeCircuit
      (model := Arithmetic.Point.Call.Control.model services)

private def scopedBankFeedbackChild :
    NestedAllocationScopeChild (Arithmetic.Point.Call.Control.model services) outer
      (scopedBankTableShapes capacity high low) (feedbackShapes capacity low) :=
  fun table feedback => data.scopedFeedback services reflection table feedback

private def ScopedFeedbackStaticBound (chainLimit : Nat) : Prop :=
  ∀ {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx (scopedBankTableShapes capacity high low))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx (feedbackShapes capacity low)),
    (scopedBankFeedbackChild data services reflection table feedback).size ≤ chainLimit

private lemma scoped_bank_lexical_size :
    (data.bankWithScopedQueries services reflection).size =
      (@with_two_allocated_scopes (Arithmetic.Point.Call.Control.model services) outer
        (scopedBankTableShapes capacity high low)
        (feedbackShapes capacity low) (scopedBankValueChild data services)
        (scopedBankFeedbackChild data services reflection)).size := rfl

private lemma scoped_bank_values_size
    {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (scopedBankTableShapes capacity high low)) :
    (scopedBankValueChild data services table).size ≤
      TableFrame.complete_table_static_budget (high + low + 1) :=
  TableFrame.runtime_table_static_size_le (model := Arithmetic.Point.Call.Control.model services)
    (bankTableData (highRemaining := high) (lowWidth := low) data.frame data.row table)

private lemma shared_feedback_shapes_length (capacity count : Nat) :
    (Storage.shapes (.shared capacity) count).length = capacity + count + 2 := by
  unfold Storage.shapes
  exact List.length_ofFn

private def scopedBankComponentBound (capacity high low chainLimit : Nat) : Nat :=
  (scopedBankTableShapes capacity high low).length +
    (1 + TableFrame.complete_table_static_budget (high + low + 1) +
      ((feedbackShapes capacity low).length + chainLimit))

private lemma scoped_bank_static_size_le (chainLimit : Nat)
    (chain : ScopedFeedbackStaticBound data services reflection chainLimit) :
    (data.bankWithScopedQueries services reflection).size ≤
      scopedBankComponentBound capacity high low chainLimit := by
  let model := Arithmetic.Point.Call.Control.model services
  let tableShapes := scopedBankTableShapes capacity high low
  let shapes := feedbackShapes capacity low
  let budget := TableFrame.complete_table_static_budget (high + low + 1)
  let first : AllocationScopeChild model outer tableShapes :=
    fun table => scopedBankValueChild data services table
  let next : NestedAllocationScopeChild model outer tableShapes shapes :=
    fun table feedback => scopedBankFeedbackChild data services reflection table feedback
  have whole := @with_two_allocated_scopes_size_le model outer tableShapes shapes
    first next budget chainLimit (fun table => scoped_bank_values_size data services table) chain
  exact (scoped_bank_lexical_size data services reflection).le.trans whole

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
