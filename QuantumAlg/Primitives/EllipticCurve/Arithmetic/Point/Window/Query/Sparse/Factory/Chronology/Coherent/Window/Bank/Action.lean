/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome

/-! # Assemble an exact column of the actual paid head and measured point bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace.AllocationSource Query.Sparse.Sequence
open ClassicalAlgorithms.Modular QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
  {S Rest : Register}
  (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))
  (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)

private def actual_bank_column_assembly
    (entry : Store outer × (services.HiddenState × History))
    (outcome :
      let column := bankTerminalColumnData bank
      CompletePointOutcome column.physical column.source (services := services))
    (start last : (outer.register.prod (S.prod Reference)).Index) (phase : ℂ) :=
  let table := terminalTableFrame outer capacity high low
  let Initial := History × (actualWindowResetCode ports scratch services).Path
  let Paid := (bank.commonPaidTableCode services table.2).Path
  let Ref := S.prod Reference
  let head := actual_supported_fed_head_operator bank ports scratch partition services environment
    spec Reference state clear
  let column := bankTerminalColumnData bank
  let point := common_column_recorded_blocks column environment Ref
    (History := Initial × Paid) head.output
  let released := finish_original_bank_exit bank services Ref (History := Initial) point.output
  fun fed first second =>
    PLift.up (certified_bank_exit_column_action head point released entry outcome start last
      fed phase first second)

private def actual_paid_bank_column
    (entry : Store outer × (services.HiddenState × History))
    (outcome :
      let column := bankTerminalColumnData bank
      CompletePointOutcome column.physical column.source (services := services))
    (start last : (outer.register.prod (S.prod Reference)).Index) (phase : ℂ) :=
  let recorded := raw_fed_bank_partition_blocks bank ports scratch partition services
    environment spec Reference state clear
  let compose := actual_bank_column_assembly bank ports scratch partition services
    environment spec Reference state clear entry outcome start last phase
  fun fed first second =>
    let action := (compose fed first second).down
    PLift.up (show PointColumnAction (recorded.operator entry outcome) start last phase
      from action)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
