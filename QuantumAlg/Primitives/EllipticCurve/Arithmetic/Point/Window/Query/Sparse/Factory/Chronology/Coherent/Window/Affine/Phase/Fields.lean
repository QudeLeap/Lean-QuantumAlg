/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application

/-! # Fieldwise agreement of one real measured phase frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

private def MeasuredPhaseFrame.FieldAgrees {Entry Outcome Value : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R)
    (actual : MeasuredActionProof R → Value) (required : MeasuredAffineCertificate R → Value) :
    Prop :=
  ∀ entry outcome valid, actual (frame.native entry outcome valid) =
    required (frame.certificate entry outcome)

private lemma MeasuredPhaseFrame.agrees_of_fields {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R)
    (operator : frame.FieldAgrees MeasuredActionProof.operator MeasuredAffineCertificate.operator)
    (start : frame.FieldAgrees MeasuredActionProof.start MeasuredAffineCertificate.start)
    (stop : frame.FieldAgrees MeasuredActionProof.stop MeasuredAffineCertificate.measuredTarget)
    (weight : frame.FieldAgrees MeasuredActionProof.coefficient MeasuredAffineCertificate.weight) :
    frame.Agrees := by
  intro entry outcome valid
  exact ⟨operator entry outcome valid, start entry outcome valid,
    stop entry outcome valid, weight entry outcome valid⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
