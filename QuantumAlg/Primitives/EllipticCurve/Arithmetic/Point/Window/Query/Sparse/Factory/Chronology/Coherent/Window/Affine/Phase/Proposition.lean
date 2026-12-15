/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # A single proved window phase on its actual inputs and returned mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

private def MeasuredPhaseFrame.Conclusion {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (entry : Entry) (outcome : Outcome) : Prop :=
  let paid := frame.certificate entry outcome
  ColumnPhaseLaw paid.operator paid.start paid.next paid.arithmetic paid.incoming paid.outgoing

private lemma MeasuredPhaseFrame.conclusion_of_agreement {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (agrees : frame.Agrees)
    (entry : Entry) (outcome : Outcome) (valid : frame.valid entry outcome) :
    frame.Conclusion entry outcome :=
  (frame.phase agrees entry outcome valid).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
