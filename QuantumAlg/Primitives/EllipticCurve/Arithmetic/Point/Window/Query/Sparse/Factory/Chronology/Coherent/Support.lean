/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Support.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset.Reference
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Locality.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation

/-! # Pure mathematical reference support through all actual stages of the sparse window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

noncomputable section

private lemma with_cells_reference_supported
    {ctx : RuntimeCtx .quantum}
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (every : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport ctx inner)
      (separated : cells.TransportSeparated lift)
      (same : ctx.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      ReferenceSupported (body cells distinct lift separated same extension) environment) :
    ReferenceSupported (withCellsWithQuantumWires
      (model := .quantum gates oracles operations services) ctx shapes body) environment := by
  apply withCellsWithQuantumWiresFrom_property
    (model := .quantum gates oracles operations services) (Transport.id ctx) rfl shapes body
    (fun {_} _ _ code => ReferenceSupported code environment)
  · intro inner lift same key shape fresh code available
    exact ReferenceSupported.workspace environment key shape fresh code available
  · exact every

private lemma runtime_table_reference_supported {ctx : RuntimeCtx .quantum}
    {capacity count : Nat} (table : TableFrame ctx capacity (2 ^ count))
    (spec : ModulusSpec capacity) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) :
    ReferenceSupported (table.runtimeCircuit (model := Call.Control.model services))
      environment := by
  intro Reference allowed History _ state live
  exact actual_runtime_table_reference_supported table spec services environment
    Reference state allowed live

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private lemma feedback_body_reference_supported {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1))))
    (feedback : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ low))) :
    ReferenceSupported (bank.commonFeedbackCode services table feedback) environment := by
  let column := bankColumnData bank table feedback
  exact ReferenceSupported.embed_identity
    (fixed_circuit_reference_supported (column.commonChainCode (services := services)) environment)

private lemma feedback_scope_reference_supported {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1)))) :
    ReferenceSupported (bank.commonFeedbackScopeCode services table) environment := by
  unfold BankScopeProgramData.commonFeedbackScopeCode
  apply with_cells_reference_supported
  intro feedbackCtx cells distinct lift separated same extension
  exact feedback_body_reference_supported bank services environment table
    ⟨cells, distinct, lift, separated, same, extension⟩

private lemma paid_table_reference_supported {tableCtx : RuntimeCtx .quantum}
    (frame : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1)))) :
    ReferenceSupported (bank.commonPaidTableCode services frame) environment := by
  let spec : ModulusSpec capacity :=
    { modulus := Arithmetic.Sparse.modulus params
      two_le := Nat.succ_le_of_lt bank.nontrivial
      le_capacity := (Nat.le_of_lt (Arithmetic.Sparse.modulus_lt_capacity params)).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two bank.within) }
  let table := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row frame
  exact runtime_table_reference_supported (count := high + low + 1) table spec services environment

private lemma common_table_reference_supported {tableCtx : RuntimeCtx .quantum}
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (high + low + 1)))) :
    ReferenceSupported (bank.commonTableCode services table) environment :=
  Eq.mpr (congrArg (fun code => ReferenceSupported code environment)
    (bank.common_tableCode_eq_paid_seq services table))
    ((paid_table_reference_supported bank services environment table).seq
      (feedback_scope_reference_supported bank services environment table))

private lemma common_bank_reference_supported :
    ReferenceSupported (bank.commonCode services) environment := by
  unfold BankScopeProgramData.commonCode
  apply with_cells_reference_supported
  intro tableCtx tableCells tableDistinct tableLift tableSeparated tableSame tableExtension
  exact common_table_reference_supported bank services environment
    ⟨tableCells, tableDistinct, tableLift, tableSeparated, tableSame, tableExtension⟩

private lemma retained_window_reference_supported (totalBits start : Nat)
    (within : start + (high + low + 1) ≤ totalBits) :
    ReferenceSupported (retainedWindowBlock bank totalBits start within services) environment := by
  let ports := retainedWindowPorts bank totalBits start within
  let scratch := MeasurementCells.reference outer 2 (2 * totalBits + 1) 0
  let reset := actual_window_reset_reference_supported ports scratch services environment
  let point := common_bank_reference_supported (retainWindowBankData bank totalBits)
    services environment
  have observe : ReferenceSupported
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports) environment := by
    intro Reference allowed History _ state support
    exact window_sourceInverse_reference_support (allowAllocation := true)
      ports environment Reference allowed state support
  exact reset.seq (point.seq observe)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
