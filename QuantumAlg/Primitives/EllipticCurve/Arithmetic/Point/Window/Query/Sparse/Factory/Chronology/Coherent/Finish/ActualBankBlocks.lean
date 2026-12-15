/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Bank.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Bank.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Operator

/-! # The complete raw-fed window bank has the actual two measured arithmetic calls and exits -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalWorkspace.AllocationSource
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def certified_bank_from_records
    {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} {original : ExecutionState Original Outer}
    (head : ScopedUnitaryHead (Prepared := Prepared) (S := Inner) original)
    (arithmetic : MeasuredColumnBlocks Prepared Measured Outcome head.output)
    {returned : ExecutionState Returned Outer}
    {release : Measured → Returned} {endDecision : DecidableEq Returned}
    (exit : returned = @ExecutionState.mapClassical Measured Returned _ _ Outer endDecision
      (castScopeRegister head.scope.symm arithmetic.output) release) :
    MeasuredColumnBlocks Original Returned Outcome original where
  output := returned
  decide := endDecision
  record entry outcome := release (arithmetic.record (head.record entry) outcome)
  operator entry outcome := cast (congrArg HilbertOperator head.scope.symm)
    (arithmetic.operator (head.record entry) outcome * (head.operator : HilbertOperator Inner))
  actual := (Execution.bank_blocks_from_records (scope := head.scope)
    (original := original) (prepared := head.output) (measured := arithmetic.output)
    (returned := returned) (prepare := head.record) (measure := arithmetic.record)
    (release := release) (head := head.operator) (point := arithmetic.operator)
    head.actual arithmetic.actual exit).down

private def certified_bank_with_exit {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} {original : ExecutionState Original Outer}
    (head : ScopedUnitaryHead (Prepared := Prepared) (S := Inner) original)
    (point : MeasuredColumnBlocks Prepared Measured Outcome head.output)
    (exit : RecordedScopeExit (D := Returned) (S := Outer) point.output) :
    MeasuredColumnBlocks Original Returned Outcome original :=
  certified_bank_from_records (returned := exit.output) (release := exit.record)
    (endDecision := exit.decide) head point exit.actual

private def measured_bank_at_rotated_head {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    {Original : Type} [Fintype Original]
    (initial : ExecutionState Original (outer.register.prod Reference))
    (entrance :
      let table := terminalTableFrame outer capacity high low
      let inner := (terminalFeedbackFrame table.1 capacity low).1
      let paid := (bank.commonPaidTableCode services table.2).Path
      ScopedUnitaryHead (S := inner.register.prod Reference)
        (Prepared := Store inner × (services.HiddenState × ((History × paid) × Unit)))
        initial) :=
  let table := terminalTableFrame outer capacity high low
  let paid := (bank.commonPaidTableCode services table.2).Path
  let column := bankTerminalColumnData bank
  let point := common_column_recorded_blocks column environment Reference
    (History := History × paid) entrance.output
  let exit := finish_original_bank_exit bank services Reference (History := History) point.output
  certified_bank_with_exit entrance point exit

private lemma finished_recorded_bank_output {Child Output : Type*}
    (finish : Child → Output) {actual released final : Output} {recorded expected : Child}
    (release : actual = released) (original : released = finish recorded)
    (measured : recorded = expected) (finished : finish expected = final) : actual = final :=
  release.trans (original.trans ((congrArg finish measured).trans finished))

private def measured_bank_output_at_rotated_head {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    {Original : Type} [Fintype Original]
    (initial : ExecutionState Original (outer.register.prod Reference))
    (entrance :
      let table := terminalTableFrame outer capacity high low
      let inner := (terminalFeedbackFrame table.1 capacity low).1
      let paid := (bank.commonPaidTableCode services table.2).Path
      ScopedUnitaryHead (S := inner.register.prod Reference)
        (Prepared := Store inner × (services.HiddenState × ((History × paid) × Unit)))
        initial) :=
  let finish := @finishBankFromChild params capacity rowCount high low outer bank services
    Reference History historyFinite
  let table := terminalTableFrame outer capacity high low
  let paid := (bank.commonPaidTableCode services table.2).Path
  let column := bankTerminalColumnData bank
  let point := common_column_recorded_blocks column environment Reference
    (History := History × paid) entrance.output
  let exit := finish_original_bank_exit bank services Reference (History := History) point.output
  let returned := measured_bank_at_rotated_head bank services environment Reference initial
    entrance
  let measured := common_column_recorded_output column environment Reference entrance.output
  have released : returned.output = exit.output := rfl
  let original := (finish_bank_exit_output_eq bank services Reference point.output).down
  let finished : finish (finishCommonColumn column environment Reference entrance.output) =
      finishCommonBank bank services environment Reference entrance.output := rfl
  PLift.up (finished_recorded_bank_output finish released original measured finished)

private def raw_fed_bank_partition_blocks {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let reset := actualWindowResetCode ports scratch services
  let ResetPath : Type := reset.Path
  let ResetHistory : Type := History × ResetPath
  let Ref : Register := S.prod Reference
  let head := actual_supported_fed_head_operator bank ports scratch digits services
    environment spec Reference state clear
  measured_bank_at_rotated_head bank services environment Ref (History := ResetHistory)
    state head

private def actual_raw_fed_bank_blocks {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  raw_fed_bank_partition_blocks bank ports scratch digits services environment
    spec Reference state clear

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
