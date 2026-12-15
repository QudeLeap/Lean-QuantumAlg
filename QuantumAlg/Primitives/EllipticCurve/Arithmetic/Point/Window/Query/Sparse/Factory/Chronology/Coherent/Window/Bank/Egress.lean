/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ActualBankBlocks

/-! # The actual complete bank emits exactly the two paid scopes' released record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private def complete_bank_record_from_paid_exit {params : Arithmetic.Sparse.Parameters}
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
  let column := bankTerminalColumnData bank
  let Ref := S.prod Reference
  let InputHistory := History × (actualWindowResetCode ports scratch services).Path
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let head := actual_supported_fed_head_operator bank ports scratch partition services
    environment spec Reference state clear
  let point := common_column_recorded_blocks column environment Ref
    (History := InputHistory × Paid) head.output
  let outerBank := raw_fed_bank_partition_blocks bank ports scratch partition services
    environment spec Reference state clear
  let exit := finish_original_bank_exit bank services Ref (History := InputHistory) point.output
  fun (entry : Store outer × (services.HiddenState × History)) outcome =>
    let measured := point.record (head.record entry) outcome
    PLift.up (show (outerBank.record entry outcome).1 = (exit.record measured).1 from rfl)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
