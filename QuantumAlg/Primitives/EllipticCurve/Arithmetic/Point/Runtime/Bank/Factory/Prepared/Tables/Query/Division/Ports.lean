/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Division.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Construction
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport

/-! # Physical and query ports supplied by one feedback allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution ClassicalWorkspace EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalAlgorithms.EllipticCurve

/-- The existing static physical ports of one complete feedback/query/division continuation. -/
private structure DivisionPorts (ctx : RuntimeCtx .quantum) (w : Nat) where
  stream : Fin 2
  highRemaining : Nat
  lowWidth : Nat
  bounded : highRemaining + lowWidth ≤ 15
  fits : 2 ^ lowWidth ≤ w
  sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires
  table : WindowTables.TableFrame ctx w (2 ^ (highRemaining + lowWidth + 1))
  bank : OwnedBank ctx
  positions : Fin (w + 1) ↪ Fin bank.count
  placement : ∀ index,
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wire
      ((Call.Runtime.word w .numerator).bit index).wire = bank.layout.wire (positions index)
  source : CInputRef ctx (.unsignedWord (w + 1))

/-- The actual query ports under the same feedback allocator transport. -/
private def divisionBodyQuery {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (ports : DivisionPorts ctx w) (lift : Transport ctx inner)
    (same : ctx.quantumLayout.wires = inner.quantumLayout.wires)
    (feedback : Window.Sampling.Storage.Frame inner w (w + 1) (2 ^ ports.lowWidth)) :
    RuntimeQuery.DivisionParameters w inner where
  positive := RuntimeQuery.positive_of_fits ports.fits
  stream := ports.stream
  highRemaining := ports.highRemaining
  lowWidth := ports.lowWidth
  bounded := ports.bounded
  fits := ports.fits
  sameWires := ports.sameWires.trans same
  frame := ports.table.transport lift
  feedback := feedback

/-- The actual numerical Call retains the same original owned bank and protected source. -/
private def divisionBodyPhysical {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (ports : DivisionPorts ctx w) (lift : Transport ctx inner)
    (same : ctx.quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix ctx inner)
    (feedback : Window.Sampling.Storage.Frame inner w (w + 1) (2 ^ ports.lowWidth)) :
    Call.Runtime.Parameters w inner where
  sameWires := ports.sameWires.trans same
  bank := ports.bank.underPrefix extension
  positions := ports.positions
  placement := ports.placement
  results := resetResults w feedback
  scratch := feedback.temporary
  source := lift.liftInput ports.source
  stream := ports.stream
  width := ports.highRemaining + ports.lowWidth
  widthBound := ports.bounded

/-- The actual feedback frame is shared before any execution or numerical input. -/
private def divisionCellsFeedbackData {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (ports : DivisionPorts ctx w)
    (frame : QuantumAllocationFrame ctx ctx inner
      (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))) :=
  Window.Sampling.Storage.Frame.ofCells (.split w (w + 1)) frame.cells frame.distinct

/-- The same literal query ports are shared at the actual feedback context. -/
private def divisionCellsQueryData {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (ports : DivisionPorts ctx w)
    (frame : QuantumAllocationFrame ctx ctx inner
      (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))) :=
  divisionBodyQuery ports frame.transport frame.layoutWires (divisionCellsFeedbackData ports frame)

/-- The same literal division ports are shared at the actual feedback context. -/
private def divisionCellsPhysicalData {ctx inner : RuntimeCtx .quantum} {w : Nat}
    (ports : DivisionPorts ctx w)
    (frame : QuantumAllocationFrame ctx ctx inner
      (Window.Sampling.Storage.shapes (.split w (w + 1)) (2 ^ ports.lowWidth))) :=
  divisionBodyPhysical ports frame.transport frame.layoutWires frame.extension
    (divisionCellsFeedbackData ports frame)

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
