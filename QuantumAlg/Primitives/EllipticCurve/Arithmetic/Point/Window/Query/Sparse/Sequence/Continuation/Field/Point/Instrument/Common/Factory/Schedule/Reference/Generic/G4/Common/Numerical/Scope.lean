/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Exit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Placement

/-! # The original lexical releases carry the complete numerical matrix family -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Sequence

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

variable {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : BankSeedRecord bank services History →
    ((bankFeedbackContext (outer := outer) (capacity := capacity)
      (highRemaining := highRemaining) (lowWidth := lowWidth)).register.prod Reference).Index →
        FixedWindowColumnMathData curve count Branch)
  (selected : BankSeedRecord bank services History →
    ((bankFeedbackContext (outer := outer) (capacity := capacity)
      (highRemaining := highRemaining) (lowWidth := lowWidth)).register.prod Reference).Index →
        Prop)

private def placedActualBankMatrices :=
  let column := bankTerminalColumnData bank
  let source := actualBankSeedHSource bank services environment Reference state
  let completed := pointSeedHCommonCompletedBlocks column source
    (fun record basis => pointVectorPrediction column.physical (labels record basis)
      Reference basis.2) selected
  Instrument.CQ.identityEmbedBlocks (allowAllocation := true)
    (column.commonChainCode (services := services)) Reference completed

private def completedActualBankMatrices :=
  completedBankMatricesFromIdentity bank services Reference (History := History)
    (placedActualBankMatrices bank services environment Reference state labels selected)

private def ActualBankTerminalNumericalCompletion : Prop :=
  let column := bankTerminalColumnData bank
  let source := actualBankSeedHSource bank services environment Reference state
  pointCommonIdentityActualBlocks column source =
    placedActualBankMatrices bank services environment Reference state labels selected

private lemma actual_bank_terminal_numerical_completion
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (supported : ActualBankSeedNumericalSupport bank services environment Reference
      state labels selected) :
    ActualBankTerminalNumericalCompletion bank services environment Reference state
      labels selected := by
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let column := bankTerminalColumnData bank
  let source := actualBankSeedHSource bank services environment Reference state
  let paid := (bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    bank.frame bank.row table.2).runtimeCircuit (model := Call.Control.model services)
  let embed := Instrument.CQ.identityEmbedBlocks (allowAllocation := true)
    (column.commonChainCode (services := services)) Reference (History := History × paid.Path)
  have actual := point_common_identity_actual column source
  have numerical := actual_bank_seed_numerical_completion bank services environment Reference
    state labels selected sameModulus supported
  exact actual.trans (congrArg embed numerical)

private def ActualBankNumericalCompletion : Prop :=
  (fun record => (((bank.commonCode services).execute environment Reference state).block
    record).matrix) =
    completedActualBankMatrices bank services environment Reference state labels selected

/-- The complete genuine bank carries the arithmetic columns through its original two exits. -/
lemma actual_bank_numerical_completion
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (supported : ActualBankSeedNumericalSupport bank services environment Reference
      state labels selected) :
    ActualBankNumericalCompletion bank services environment Reference state labels selected := by
  have identity : actualIdentityBankBlocks bank services environment Reference state =
      placedActualBankMatrices bank services environment Reference state labels selected :=
    actual_bank_terminal_numerical_completion bank services environment Reference
      state labels selected sameModulus supported
  exact actual_bank_execute_of_identity bank services environment Reference state
    (placedActualBankMatrices bank services environment Reference state labels selected) identity

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
