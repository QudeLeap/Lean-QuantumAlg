/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Numerical.Inverse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Retained

/-! # Specializing the retained matrix law to the sparse bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution
open ClassicalAlgorithms.EllipticCurve
open Query.Sparse.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth totalBits : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (ports : Ports outer totalBits (highRemaining + lowWidth + 1))
  (scratch : CWriteRef outer (.finite 2))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer Reference (services.HiddenState × History))

variable {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : BankResetSeedRecord data ports scratch services (History := History) →
    BankWindowBasis (outer := outer) (capacity := capacity) (highRemaining := highRemaining)
      (lowWidth := lowWidth) Reference → FixedWindowColumnMathData curve count Branch)
  (selected : BankResetSeedRecord data ports scratch services (History := History) →
    BankWindowBasis (outer := outer) (capacity := capacity) (highRemaining := highRemaining)
      (lowWidth := lowWidth) Reference → Prop)

private def RetainedBankWindowMatrix : Prop :=
  let reset := actualWindowResetCode ports scratch services
  let bank := data.commonCode services
  let predicted := completedActualBankMatrices data services environment Reference
    (reset.execute environment Reference state) labels selected
  RetainedWindowMatrix ports reset bank environment state predicted

/-- The original right-associated window code obeys the retained-record matrix
formula at its own chronological record, with the same actual measured mask. -/
lemma retained_bank_window_matrix
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (support : data.NativeWindowNumericalSupport ports scratch services environment
      Reference state labels selected) :
    data.RetainedBankWindowMatrix ports scratch services environment Reference
      state labels selected := by
  let reset := actualWindowResetCode ports scratch services
  let bank := data.commonCode services
  have measured := data.native_window_inverse_matrix ports scratch services environment
    Reference state labels selected sameModulus support
  exact retained_window_from_nested ports reset bank environment state _ measured

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
