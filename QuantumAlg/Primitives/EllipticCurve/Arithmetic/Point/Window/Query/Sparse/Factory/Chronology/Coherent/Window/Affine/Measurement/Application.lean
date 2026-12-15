/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Agreement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Certificate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal

/-! # Apply a pointwise certified physical phase frame without expanding its proof fields -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

private structure MeasuredPhaseFrame (Entry Outcome : Type) (R : Register) where
  certificate : Entry → Outcome → MeasuredAffineCertificate R
  valid : Entry → Outcome → Prop
  native : ∀ entry outcome, valid entry outcome → MeasuredActionProof R

private def measured_phase_frame_from_pair {Entry Mask Digit : Type} {R : Register}
    (certificate : Entry → Mask × Digit → MeasuredAffineCertificate R)
    {valid : Entry → Mask → Digit → Prop}
    (native : ∀ entry mask digit, valid entry mask digit → MeasuredActionProof R) :
    MeasuredPhaseFrame Entry (Mask × Digit) R where
  certificate := certificate
  valid entry outcome := valid entry outcome.1 outcome.2
  native entry outcome := native entry outcome.1 outcome.2

private def MeasuredPhaseFrame.Agrees {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) : Prop :=
  ∀ entry outcome valid, NativePhaseFieldAgreement
    (frame.certificate entry outcome) (frame.native entry outcome valid)

private def MeasuredPhaseFrame.phase {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R)
    (agrees : frame.Agrees) (entry : Entry) (outcome : Outcome)
    (valid : frame.valid entry outcome) :=
  phase_of_matching_native_fields (frame.certificate entry outcome)
    (frame.native entry outcome valid)
    (agrees entry outcome valid)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
