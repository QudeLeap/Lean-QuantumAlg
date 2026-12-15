/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Inverse

/-! # Candidate rows use the actual post-reset operands and paid sparse bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Window.Source Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev chronologicalHigh {scalarWidth : Nat} (capacity : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  (chronologicalStep (scalarWidth := scalarWidth) position).queryHighRemaining capacity

private abbrev chronologicalLow {scalarWidth : Nat} (capacity : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  (chronologicalStep (scalarWidth := scalarWidth) position).queryLowWidth capacity

variable {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth rows : Nat}
  {outer : RuntimeCtx .quantum}
  (position : ChronologicalPosition scalarWidth)
  (bank : BankScopeProgramData params capacity rows
    (chronologicalHigh (scalarWidth := scalarWidth) capacity position)
    (chronologicalLow (scalarWidth := scalarWidth) capacity position) outer)
  (offset : CInputRef outer (PointEquality.RawPointShape capacity))
  (ports : Ports outer (scalarWidth + 4)
    (chronologicalHigh (scalarWidth := scalarWidth) capacity position +
      chronologicalLow (scalarWidth := scalarWidth) capacity position + 1))
  (scratch : CWriteRef outer (.finite 2))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

private abbrev chronologicalResetState := (actualWindowResetCode ports scratch services).execute
  environment Reference state

private abbrev chronologicalBankSource :=
  actualBankSeedHSource bank services environment Reference
    (chronologicalResetState position ports scratch services environment Reference state)

private abbrev chronologicalObservedOffset :=
  @feedbackOffset capacity (chronologicalHigh (scalarWidth := scalarWidth) capacity position)
    (chronologicalLow (scalarWidth := scalarWidth) capacity position) outer offset

private def ChronologicalDivisionReads (witness : Input.Witness capacity scalarWidth) : Prop :=
  ReadSupport (chronologicalResetState position ports scratch services environment Reference state)
    (divisionInputs bank.frame offset bank.row) (chronologicalDivisionDomain position witness)

private lemma chronological_bank_seed_reads
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (workFree : BankOffsetWorkFree bank offset)
    (inputs : ChronologicalDivisionReads position bank offset ports scratch services environment
      Reference state witness) :
    ChronologicalSeedReads
      (chronologicalBankSource position bank ports scratch services environment Reference state)
      witness (chronologicalObservedOffset position offset) position
        (bankTerminalColumnData bank).table := by
  let index := chronologicalStep (scalarWidth := scalarWidth) position
  let current :=
    chronologicalResetState position ports scratch services environment Reference state
  exact actual_bank_seed_read_values bank services environment Reference current witness large
    (index.stream.val != 0) (originalWindowTableIndex index) offset workFree inputs

private def ChronologicalNumericalSupport
    (witness : Input.Witness capacity scalarWidth) : Prop :=
    let source := chronologicalBankSource position bank ports scratch services environment
      Reference state
    let observed := chronologicalObservedOffset position offset
    bank.NativeWindowNumericalSupport ports scratch services environment Reference state
      (chronologicalLabels source witness observed position)
      (chronologicalSelected source witness observed position)

private lemma chronological_bank_numerical_support
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (workFree : BankOffsetWorkFree bank offset)
    (sameStream : bank.stream = (chronologicalStep (scalarWidth := scalarWidth) position).stream)
    (inputs : ChronologicalDivisionReads position bank offset ports scratch services environment
      Reference state witness) :
    ChronologicalNumericalSupport position bank offset ports scratch services environment
      Reference state witness := by
  let source := chronologicalBankSource position bank ports scratch services environment
    Reference state
  let observed := chronologicalObservedOffset position offset
  have reads := chronological_bank_seed_reads position bank offset ports scratch services
    environment Reference state witness large workFree inputs
  let current :=
    chronologicalResetState position ports scratch services environment Reference state
  have stream := (actual_bank_seed_stream bank services environment Reference current).trans
    sameStream
  have width := actual_bank_seed_width bank services environment Reference current
  intro record row selected invalid
  exact Classical.byContradiction fun live => invalid
    (chronological_selected_domain source witness observed position
      (bankTerminalColumnData bank).table
      large stream width reads record row selected live)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
