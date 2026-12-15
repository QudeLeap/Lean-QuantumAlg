/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NativeResources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Space.Builder
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space

/-! # Reuse of the builder scratch budget after table construction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution ClassicalWorkspace EncodedBit EncodedBit.WindowLookup.RuntimeTable
open ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve.WindowTables

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

private def Ceiling {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx) (extra : SpacePool model.kind) : Prop :=
  ∀ path, code.peakResidentSpace path ≤ extra + ctx.residentSpace

private lemma allocate_peak {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (shapes : List CShape) (extra : SpacePool model.kind)
    (body : ∀ {inner : RuntimeCtx model.kind}, QuantumAllocationFrame ctx ctx inner shapes →
      Circuit model inner inner)
    (bounded : ∀ {inner : RuntimeCtx model.kind} (f : QuantumAllocationFrame ctx ctx inner shapes),
      Ceiling (body f) extra) :
    Ceiling (withCellsWithQuantumWires (model := model) ctx shapes
      (fun cells distinct lift separated same ext =>
        body ⟨cells, distinct, lift, separated, same, ext⟩))
      ((shapes.map SpacePool.ofShape).sum + extra) := by
  intro path
  exact withCellsWithQuantumWiresFrom_resident_le (model := model) (Transport.id ctx) rfl shapes
    (fun cells distinct lift separated same ext =>
      body ⟨cells, distinct, lift, separated, same, ext⟩)
    extra (fun cells distinct lift separated same ext =>
      bounded ⟨cells, distinct, lift, separated, same, ext⟩) path

/-- Construction and feedback execute in sequence and can reuse the same scratch bank. -/
def feedbackSpace (capacity lowWidth : Nat) : SpacePool .quantum :=
  ((feedbackShapes capacity lowWidth).map SpacePool.ofShape).sum +
    FixedInsertion.Word.selectedScratch capacity

def bankScratch (capacity lowWidth : Nat) : SpacePool .quantum :=
  SpacePool.max (Outer.coefficientScratchSpace .quantum capacity)
    (feedbackSpace capacity lowWidth)

/-- The unary register has at most one cell per bit of the input word. -/
def windowBits (capacity : Nat) : Nat :=
  5 * 65536 * capacity + max
    ((Outer.coefficientScratchSpace .quantum capacity) .classicalBits)
    (2 * capacity + capacity + 1 +
      (FixedInsertion.Word.selectedScratch capacity) .classicalBits)

private lemma scratch_bits (capacity lowWidth : Nat) (fits : 2 ^ lowWidth ≤ capacity) :
    (bankScratch capacity lowWidth) .classicalBits ≤ max
      ((Outer.coefficientScratchSpace .quantum capacity) .classicalBits)
      (2 * capacity + capacity + 1 +
        (FixedInsertion.Word.selectedScratch capacity) .classicalBits) := by
  apply max_le_max (Nat.le_refl _)
  exact Nat.add_le_add ((Sampling.Storage.shared_classicalBits capacity (2 ^ lowWidth)).trans_le
    (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) fits) (Nat.le_refl 1))) (Nat.le_refl _)

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)

private lemma feedback_peak {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (feedbackShapes capacity lowWidth)) :
    Ceiling (scopedFeedback data services reflection table feedback)
      (FixedInsertion.Word.selectedScratch capacity) := by
  let column := bankColumnData data table feedback
  let wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      column.physical.bank.layout.wires :=
    data.same.trans (data.wholeBank.symm.trans (column_bank_wires data table feedback).symm)
  let roles := Sampling.Storage.Frame.ofCells_parityRole feedback.cells feedback.distinct
  exact column.physicalScopedChain_peak (services := services) wires roles reflection

private lemma builder_peak {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (values : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width) :
    Outer.LiveSpace.Bound (model := model) (Outer.coefficientScratchSpace model.kind width)
      (values.runtimeCircuit (model := model)) := by
  have result := Outer.LiveSpace.builder (model := model) values spec
  rw [values.tableCircuit_eq_runtimeCircuit (model := model) spec] at result
  exact result

private lemma allocated_feedback_peak {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Ceiling (scoped_table_feedback data services reflection table)
      (feedbackSpace capacity lowWidth) :=
  allocate_peak (model := Call.Control.model services) (ctx := tableCtx)
    (feedbackShapes capacity lowWidth) (FixedInsertion.Word.selectedScratch capacity)
    (fun f => scopedFeedback data services reflection table f)
    (fun f => feedback_peak data services reflection table f)

private lemma table_peak (spec : ModulusSpec capacity)
    {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Ceiling (scopedTable data services reflection table)
      (bankScratch capacity lowWidth) := by
  intro path
  let values := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row table
  let build := values.runtimeCircuit (model := Call.Control.model services)
  let rest := scoped_table_feedback data services reflection table
  refine (Circuit.peakResidentSpace_seq build rest path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (builder_peak (model := Call.Control.model services) values spec path.1).1.trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (allocated_feedback_peak data services reflection table path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- The five arrays survive both phases. Their builder and the six queries reuse scratch. -/
lemma bankWithScopedQueries_peak (spec : ModulusSpec capacity) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path, code.peakResidentSpace path ≤
      Outer.tableSpace .quantum capacity (2 ^ (highRemaining + lowWidth + 1)) +
        bankScratch capacity lowWidth + outer.residentSpace := by
  exact allocate_peak (model := Call.Control.model services) (ctx := outer)
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (bankScratch capacity lowWidth)
    (fun f => scopedTable data services reflection f)
    (fun f => table_peak data services reflection spec f)

/-- Five arrays and a single reusable scratch bank cover every window, including a short tail. -/
lemma bankWithScopedQueries_bits (spec : ModulusSpec capacity)
    (within : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity) :
    let code := data.bankWithScopedQueries services reflection
    ∀ path, code.peakResidentSpace path .classicalBits ≤
      windowBits capacity + outer.residentSpace .classicalBits := by
  intro code path
  have entries : 2 ^ (highRemaining + lowWidth + 1) ≤ (2 : Nat) ^ 16 :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ within)
  exact (data.bankWithScopedQueries_peak services reflection spec path .classicalBits).trans
    (Nat.add_le_add (Nat.add_le_add ((Outer.tableSpace_classicalBits .quantum capacity _).trans_le
      (Nat.mul_le_mul_right capacity (Nat.mul_le_mul_left 5 entries)))
      (scratch_bits capacity lowWidth fits)) (Nat.le_refl _))

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
