/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Certificate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal

/-! # Align the four physical fields of a measured affine column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

private def NativePhaseFieldAgreement {R : Register}
    (phase : MeasuredAffineCertificate R) (measured : MeasuredActionProof R) : Prop :=
  @Eq (HilbertOperator R) (@MeasuredActionProof.operator R measured)
      (@MeasuredAffineCertificate.operator R phase) ∧
    @Eq R.Index (@MeasuredActionProof.start R measured) (@MeasuredAffineCertificate.start R phase) ∧
    @Eq R.Index (@MeasuredActionProof.stop R measured)
      (@MeasuredAffineCertificate.measuredTarget R phase) ∧
    @Eq ℂ (@MeasuredActionProof.coefficient R measured) (@MeasuredAffineCertificate.weight R phase)

private def phase_of_matching_native_fields {R : Register}
    (phase : MeasuredAffineCertificate R) (measured : MeasuredActionProof R)
    (fields : NativePhaseFieldAgreement phase measured) :=
  phase_of_native_measured_column phase measured fields.1 fields.2.1 fields.2.2.1 fields.2.2.2


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
