/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Seed

/-! # The actual sparse bank's seeded source geometry and paid row reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Window.Source Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rows high low : Nat}
  {outer : RuntimeCtx .quantum} (bank : BankScopeProgramData params capacity rows high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (current : State outer Reference (services.HiddenState × History))

private lemma actual_bank_seed_stream :
    (actualBankSeedHSource bank services environment Reference current).physical.stream =
      bank.stream := by
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  exact bank_column_stream bank table.2 feedback.2

private lemma actual_bank_seed_width :
    (actualBankSeedHSource bank services environment Reference current).physical.width =
      high + low := by
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  exact bank_column_width bank table.2 feedback.2

private def BankSeedReadValues {scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (offset : CInputRef outer (PointEquality.RawPointShape capacity)) : Prop :=
  let source := actualBankSeedHSource bank services environment Reference current
  let column := bankTerminalColumnData bank
  let observed := @feedbackOffset capacity high low outer offset
  ∀ prior, 0 < (source.state.block prior).mass →
    rawOffsetDomain witness (prior.1.read observed) ∧
    TableFrame.TableValue witness.curve column.table point prior.1

private lemma actual_bank_seed_read_values {scalarWidth baseCount : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (offset : CInputRef outer (PointEquality.RawPointShape capacity))
    (workFree : BankOffsetWorkFree bank offset)
    (inputs : ReadSupport current (divisionInputs bank.frame offset bank.row)
      (divisionInputDomain witness (signedRowPoint witness second index))) :
    BankSeedReadValues bank services environment Reference current witness
      (signedRowPoint witness second index) offset := by
  intro prior positive
  let column := bankTerminalColumnData bank
  let observed := @feedbackOffset capacity high low outer offset
  let point := signedRowPoint witness second index
  have reads := actual_seed_post bank offset services environment Reference current witness large
    second index workFree inputs
  exact (divisionPostDomain_read_iff witness point column.table observed prior.1).mp
    (reads prior positive)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
