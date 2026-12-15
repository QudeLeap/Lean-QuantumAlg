/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed

/-! # The actual six-query common chain reuses one paid native mask-copy bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution Execution.ClassicalWorkspace
open EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev WindowReflection (capacity : Nat) :=
  UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical
    (encoding capacity).width).toQuantum

namespace Sampling.Storage.Frame

private lemma castWrite_role {kind : ProblemKind} {ctx : RuntimeCtx kind} {before after : CShape}
    (same : before = after) (reference : CWriteRef ctx before) :
    (castWrite same reference).role = reference.role := by
  cases same
  rfl

private lemma ofCells_parityRole {ctx : RuntimeCtx .quantum} {capacity parityCount : Nat}
    (cells : Cells ctx (shapes (.shared capacity) parityCount)) (distinct : cells.Distinct)
    (index : Fin parityCount) :
    ((ofCells (.shared capacity) cells distinct).parity index).role = .workspace := by
  change (parityOfCells (.shared capacity) cells index).role = .workspace
  unfold parityOfCells
  rw [castWrite_role]
  exact workspaceCells_refAt_role _ _ _

end Sampling.Storage.Frame

namespace Query.Sparse.Source.WindowProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wholeBank : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (copies : Cells ctx (copyShapes capacity)) (distinct : copies.Distinct)
  (parityRoles : ∀ index, (data.feedback.parity index).role = .workspace)

private def fixedQuery (services : ClassicalOracleModel) (occurrence : Fin 6) :
    Circuit (Call.Control.model services) ctx ctx false :=
  let layout := data.source.parameters occurrence
  RuntimeTable.FixedInsertion.circuit (services := services) layout data.physical.bank wholeBank
    copies distinct parityRoles data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask (data.source.body params
      data.physical.within occurrence)

end Query.Sparse.Source.WindowProgramData

namespace Query.Sparse.Sequence.BankScopeProgramData

private abbrev feedbackShapes (capacity lowWidth : Nat) :=
  Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)

private lemma column_bank_wires {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx inner : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx inner (feedbackShapes capacity lowWidth)) :
    (bankColumnData data table feedback).physical.bank.layout.wires = data.bank.layout.wires := by
  simp only [bankColumnData, bankColumnPair, feedbackAllocationData, feedbackData, feedbackPhysical,
    bankParameters, OwnedBank.underPrefix, OwnedBank.underEntries]

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
