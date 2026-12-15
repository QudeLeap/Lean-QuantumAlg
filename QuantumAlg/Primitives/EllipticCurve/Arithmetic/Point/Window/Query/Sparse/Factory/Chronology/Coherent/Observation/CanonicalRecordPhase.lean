/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Proposition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # The same one-window phase law on each record has a specified basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def PhaseOnCanonicalBasis {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (ready : Entry → Prop)
    (start finish : R.Index) : Prop :=
  ∀ entry outcome, ready entry →
    let native := frame.certificate entry outcome
    ColumnPhaseLaw native.operator start finish native.arithmetic native.incoming native.outgoing

private lemma record_phase_on_canonical_basis {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (ready : Entry → Prop)
    (start finish : R.Index) (proved : frame.ProvesPhaseFor ready)
    (initial : ∀ entry outcome, (frame.certificate entry outcome).start = start)
    (terminal : ∀ entry outcome, (frame.certificate entry outcome).next = finish) :
    PhaseOnCanonicalBasis frame ready start finish := by
  intro entry outcome allowed
  let first := initial entry outcome
  let last := terminal entry outcome
  exact (canonicalize_recorded_phase first last (PLift.up (proved entry outcome allowed))).down


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
