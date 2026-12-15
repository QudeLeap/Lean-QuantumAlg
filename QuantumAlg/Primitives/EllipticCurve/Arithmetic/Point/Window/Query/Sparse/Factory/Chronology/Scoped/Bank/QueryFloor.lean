/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NativeResources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Charge
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program.QueryFloor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime

/-! # Lower bounds from the six paid selected queries inside the lexical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace EncodedBit EncodedBit.WindowLookup.RuntimeTable
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Source.WindowProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)

private lemma query_floor (index : Fin 6) :
    let query := data.physicalScopedQuery wires roles services index
    ∀ path, FixedInsertion.Word.selectedFloor capacity lowWidth highRemaining ≤
      operations query path := by
  intro query path
  exact (FixedInsertion.Word.selected_classical (services := services)
    (data.source.parameters index) data.physical.bank wires roles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within index) path).1

private lemma chain_floor
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    let code := data.physicalScopedChain wires roles services reflect
    ∀ path, 6 * FixedInsertion.Word.selectedFloor capacity lowWidth highRemaining ≤
      operations code path :=
  Chain.Program.Children.circuit_queryFloor_le operations
    (fun first last path => StoredWordInput.classicalWeight_seq first last path)
    (data.scopedChainChildrenWith (data.physicalScopedQuery wires roles services)
      (data.physical.native reflect)) _ (query_floor data wires roles)

end Query.Sparse.Source.WindowProgramData

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Count the six query occurrences independently of any setup and arithmetic charges. -/
def bankFloor (capacity high low : Nat) :=
  6 * FixedInsertion.Word.selectedFloor capacity low high

private abbrev shortfall (services : ClassicalOracleModel) (minimum : Nat) :
    PathCharge services :=
  fun code path => minimum - bankOperations services code path

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private lemma feedback_floor {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth))
    (path : (scopedFeedback data services reflection table feedback).Path) :
    shortfall services (bankFloor capacity highRemaining lowWidth)
      (scopedFeedback data services reflection table feedback) path ≤ 0 := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact (Nat.sub_eq_zero_of_le
    (column.chain_floor (services := services) wires roles reflection path)).le

private lemma right_shortfall {ctx : RuntimeCtx .quantum} (limit : Nat)
    (first last : Circuit (Call.Control.model services) ctx ctx)
    (right : PathLimit (shortfall services limit) last 0) :
    PathLimit (shortfall services limit) (first.seq last) 0 := by
  intro path
  have enough := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero (right path.2))
  exact (Nat.sub_eq_zero_of_le ((enough.trans (Nat.le_add_left _ _)).trans_eq
    (StoredWordInput.classicalWeight_seq first last path).symm)).le

private lemma table_floor {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    PathLimit (shortfall services (bankFloor capacity highRemaining lowWidth))
      (scopedTable data services reflection table) 0 := by
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model services)
  let rest := scoped_table_feedback data services reflection table
  exact right_shortfall services _ build rest
    (table_feedback_pathBound data services reflection
      (shortfall services (bankFloor capacity highRemaining lowWidth))
      (fun _ _ _ _ _ _ => rfl) table (feedback_floor data services reflection table))

/-- Nonnegative builder and ancillary charges cannot reduce the six actual query costs. -/
lemma bankWithScopedQueries_floor :
    let code := data.bankWithScopedQueries services reflection
    ∀ path : code.Path, bankFloor capacity highRemaining lowWidth ≤
      bankOperations services code path := by
  let charge : PathCharge services := shortfall services
    (bankFloor capacity highRemaining lowWidth)
  have bound := pathLimit_of_eq charge
    (bankWithScopedQueries_eq_tableSequence data services reflection)
    (bankTableSequence_pathBound data services reflection charge (fun _ _ _ _ _ _ => rfl)
      0 (table_floor data services reflection))
  exact fun path => Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero (bound path))

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
