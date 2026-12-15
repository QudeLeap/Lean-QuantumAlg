/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WindowHeadRecord

/-! # The returned table and feedback record still has the same encoded physical point label -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource ClassicalAlgorithms.Modular
open Query.Sparse.Sequence ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma rebase_prepared_pure_record {Record : Type} [Fintype Record] {R : Register}
    (state : ExecutionState Record R) (entry : Record) (old new : R.Index)
    (actual : state = MeasurementCells.retainedSingleton entry
      (DensityOperator.ofPure (NormalizedVector.ket old))) (basis : old = new) :
    state = MeasurementCells.retainedSingleton entry
      (DensityOperator.ofPure (NormalizedVector.ket new)) :=
  actual.trans (congrArg (fun label => MeasurementCells.retainedSingleton entry
    (DensityOperator.ofPure (NormalizedVector.ket (R := R) label))) basis)

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)

private def bank_shifted_point_basis (Reference : Register)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      outer.quantumLayout.wires) (raw : Raw capacity) (reference : Reference.Index) :=
  let layout := (QubitLayout.canonical (encoding capacity).width)
  let encoded := layout.basisEquiv.symm ((encoding capacity).encode raw)
  let first := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let second := Sampling.Storage.shapes (.shared capacity) (2 ^ low)
  let physical := (bankTerminalColumnData bank).physical
  let moved := two_workspace_basis_lifts (ctx := outer) layout.toQuantum Reference
    first second same physical.sameWires encoded reference
  PLift.up moved

private def actual_paid_prepared_point_record {totalBits : Nat}
    (ports : Ports outer totalBits (high + low + 1))
    (scratch : CWriteRef outer (.finite 2)) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (spec : ModulusSpec capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (original : Store outer × (services.HiddenState × History))
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      outer.quantumLayout.wires) (raw : Raw capacity) (reference : Reference.Index)
    (clear : ∀ bit, (basisOfEqualWires
      (QubitLayout.canonical (encoding capacity).width).toQuantum outer.quantumLayout same
      ((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
        ((encoding capacity).encode raw))) (ports.wires bit) = 0) :=
  let layout := QubitLayout.canonical (encoding capacity).width
  let encoded := layout.basisEquiv.symm ((encoding capacity).encode raw)
  let initial := (basisOfEqualWires layout.toQuantum outer.quantumLayout same encoded, reference)
  let actual := (bank_head_pure_record bank ports scratch services environment spec Reference
    original initial clear).down
  let native := (bank_shifted_point_basis bank Reference same raw reference).down
  PLift.up (rebase_prepared_pure_record _ _ _ _ actual native)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
