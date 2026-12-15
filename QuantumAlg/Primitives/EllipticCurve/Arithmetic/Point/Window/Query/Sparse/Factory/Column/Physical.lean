/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Allocation.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage

/-! # The original column on its two allocated frames -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence

open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount highRemaining lowWidth : Nat}
    {outer tableCtx feedbackCtx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))

def bankColumnPair :=
  feedbackAllocationData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.within data.odd data.nontrivial (data.same.trans tableAllocation.layoutWires)
    (data.bank.underPrefix tableAllocation.extension)
    (data.wholeBank.trans tableAllocation.layoutWires) data.stream data.bounded data.fits
    (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
      data.frame data.row tableAllocation) feedbackAllocation

def bankColumnData : Query.Sparse.Source.WindowProgramData params capacity highRemaining lowWidth
    feedbackCtx data.bounded where
  physical := (bankColumnPair data tableAllocation feedbackAllocation).1
  fits := data.fits
  table := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row tableAllocation).transport feedbackAllocation.transport
  feedback := Sampling.Storage.Frame.ofCells (.shared capacity)
    feedbackAllocation.cells feedbackAllocation.distinct

lemma bank_column_source :
    (bankColumnData data tableAllocation feedbackAllocation).source =
      (bankColumnPair data tableAllocation feedbackAllocation).2 := rfl

lemma bank_column_stream :
    (bankColumnData data tableAllocation feedbackAllocation).physical.stream = data.stream := rfl

lemma bank_column_width :
    (bankColumnData data tableAllocation feedbackAllocation).physical.width =
      highRemaining + lowWidth := rfl

end

end Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
