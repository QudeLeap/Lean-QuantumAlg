/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Saved.Readout

/-! # The physical sparse window followed by the actual measured inverse -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution
open ClassicalAlgorithms.EllipticCurve
open Query.Sparse.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth totalBits : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (ports : Ports outer totalBits (highRemaining + lowWidth + 1))
  (scratch : CWriteRef outer (.finite 2))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

private def resetBankState :=
  (actualWindowResetCode ports scratch services).execute environment Reference state

private abbrev BankResetSeedRecord :=
  BankSeedRecord data services (History × (actualWindowResetCode ports scratch services).Path)

private abbrev BankWindowBasis :=
  ((bankFeedbackContext (outer := outer) (capacity := capacity)
    (highRemaining := highRemaining) (lowWidth := lowWidth)).register.prod Reference).Index

variable {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : BankResetSeedRecord data ports scratch services (History := History) →
    BankWindowBasis (outer := outer) (capacity := capacity) (highRemaining := highRemaining)
      (lowWidth := lowWidth) Reference → FixedWindowColumnMathData curve count Branch)
  (selected : BankResetSeedRecord data ports scratch services (History := History) →
    BankWindowBasis (outer := outer) (capacity := capacity) (highRemaining := highRemaining)
      (lowWidth := lowWidth) Reference → Prop)

private def NativeWindowNumericalSupport : Prop :=
  ActualBankSeedNumericalSupport data services environment Reference
    (resetBankState ports scratch services environment Reference state) labels selected

private def NativeWindowInverseMatrix : Prop :=
  let reset := resetBankState ports scratch services environment Reference state
  let bank := (data.commonCode services).execute environment Reference reset
  let inverse := liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports
  let prediction := completedActualBankMatrices data services environment Reference reset
    labels selected
  ∀ returned,
    ((inverse.execute environment Reference bank).block returned).matrix =
      inverseReadoutMatrices (services := services) (Reference := Reference)
        ports prediction returned

/-- The original reset, six-query common bank and measured inverse use one retained mask on
both sides of the full complex matrix, with the original Store, service state and history. -/
lemma native_window_inverse_matrix
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (support : data.NativeWindowNumericalSupport ports scratch services environment
      Reference state labels selected) :
    data.NativeWindowInverseMatrix ports scratch services environment Reference
      state labels selected := by
  let reset := resetBankState ports scratch services environment Reference state
  let bank := (data.commonCode services).execute environment Reference reset
  have numeric := actual_bank_numerical_completion data services environment Reference
    reset labels selected sameModulus support
  intro record
  refine (inverse_readout_matrix ports environment bank record).trans ?_
  exact congrArg (fun blocks => inverseReadoutMatrices
    (services := services) (Reference := Reference) ports blocks record) numeric

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
