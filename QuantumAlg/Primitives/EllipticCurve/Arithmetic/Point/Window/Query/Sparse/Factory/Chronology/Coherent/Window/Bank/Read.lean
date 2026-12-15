/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Egress
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ProtectedExit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ProtectedRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Chain

/-! # The full same-record bank retains the actual previous result before inverse feedback -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private def readings_preserved_in_order {Value : Type} {actual outside inside fed start : Value}
    (identified : actual = outside) (released : outside = inside)
    (arithmetic : inside = fed) (prepare : fed = start) : PLift (actual = start) :=
  ⟨identified.trans (released.trans (arithmetic.trans prepare))⟩

private def bank_terminal_read
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) (Reference : Register) {History : Type} [Fintype History]
    (child : State (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) Reference (BankExitHistory bank services (History := History)))
    (entry : Store (BankExitChildContext (outer := outer) (capacity := capacity)
      (high := high) (low := low)) × BankExitHistory bank services (History := History))
    {shape : CShape} (read : CInputRef outer shape) :=
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  let observed := feedback.2.transport.liftInput (table.2.transport.liftInput read)
  let exit := finish_original_bank_exit bank services Reference child
  let same := (original_bank_exit_keeps_read bank services Reference child read entry).down
  PLift.up (show (exit.record entry).1.read read = entry.1.read observed from same)

private def original_bank_keeps_read {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  let column := bankTerminalColumnData bank
  let Ref := S.prod Reference
  let InputHistory := History × (actualWindowResetCode ports scratch services).Path
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let head := actual_supported_fed_head_operator bank ports scratch partition services
    environment spec Reference state clear
  let point := common_column_recorded_blocks column environment Ref
    (History := InputHistory × Paid) head.output
  let emitted := complete_bank_record_from_paid_exit bank ports scratch partition services
    environment spec Reference state clear
  fun {shape : CShape} (read : CInputRef outer shape) scratchFree workFree columnFree entry =>
    let input := head.record entry
    let observed := feedback.2.transport.liftInput (table.2.transport.liftInput read)
    let headRead := (actual_head_keeps_read bank services environment spec ports scratch partition
      Reference state clear (shape := shape) read scratchFree workFree entry).down
    let prepared : input.1.read observed = entry.1.read read := headRead
    fun outcome =>
      let intermediate := point.record input outcome
      let pointRead : intermediate.1.read observed = input.1.read observed :=
        (common_column_record_keeps_read column environment Ref head.output
          (shape := shape) observed columnFree input outcome).down
      let released := (bank_terminal_read bank services Ref point.output intermediate read).down
      let shown := congrArg (fun store : Store outer => store.read read) (emitted entry
        outcome).down
      readings_preserved_in_order shown released pointRead prepared

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
