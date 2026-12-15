/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table

/-! # Numerical completion on the true feedback-frame input of any paid bank -/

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

private abbrev bankFeedbackContext :=
  (terminalFeedbackFrame (terminalTableFrame outer capacity highRemaining lowWidth).1
    capacity lowWidth).1

private abbrev BankSeedRecord (History : Type) :=
  let table := terminalTableFrame outer capacity highRemaining lowWidth
  let paid := bank.commonPaidTableCode services table.2
  Store (bankFeedbackContext (outer := outer) (capacity := capacity)
    (highRemaining := highRemaining) (lowWidth := lowWidth)) ×
      (services.HiddenState × ((History × paid.Path) × (Unit × Unit)))

private lemma actual_bank_seed_geometry :
    CommonSeedHGeometry (bankTerminalColumnData bank)
      (actualBankSeedHSource bank services environment Reference state) := by
  constructor
  · rfl
  · rfl
  · rfl
  · let table := terminalTableFrame outer capacity highRemaining lowWidth
    let feedback := terminalFeedbackFrame table.1 capacity lowWidth
    exact bank_column_width bank table.2 feedback.2

variable {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : BankSeedRecord bank services History →
    ((bankFeedbackContext (outer := outer) (capacity := capacity)
      (highRemaining := highRemaining) (lowWidth := lowWidth)).register.prod Reference).Index →
        FixedWindowColumnMathData curve count Branch)
  (selected : BankSeedRecord bank services History →
    ((bankFeedbackContext (outer := outer) (capacity := capacity)
      (highRemaining := highRemaining) (lowWidth := lowWidth)).register.prod Reference).Index →
        Prop)

private def ActualBankSeedNumericalSupport : Prop :=
  CommonSeedHSupported (bankTerminalColumnData bank)
    (actualBankSeedHSource bank services environment Reference state) labels selected

private def ActualBankSeedNumericalCompletion : Prop :=
  CommonSeedHNumericalCompletion (bankTerminalColumnData bank)
    (actualBankSeedHSource bank services environment Reference state) labels selected

/-- Apply the complete active and inactive column law to the actual paid bank's Seed and
Hadamard, using its own allocation, source labels, and chronological record. -/
lemma actual_bank_seed_numerical_completion
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (supported : ActualBankSeedNumericalSupport bank services environment Reference
      state labels selected) :
    ActualBankSeedNumericalCompletion bank services environment Reference state labels selected :=
  common_seed_h_numerical_completion (bankTerminalColumnData bank)
    (actualBankSeedHSource bank services environment Reference state) labels selected
    (actual_bank_seed_geometry bank services environment Reference state) sameModulus supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
