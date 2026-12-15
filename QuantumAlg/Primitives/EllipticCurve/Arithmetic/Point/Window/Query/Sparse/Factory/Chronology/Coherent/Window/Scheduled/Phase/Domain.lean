/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Proposition

/-! # Apply the original measured phase to the actual legal paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def MeasuredPhaseFrame.ProvesPhaseFor {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (allowed : Entry → Prop) : Prop :=
  ∀ entry outcome, allowed entry → frame.Conclusion entry outcome

private lemma MeasuredPhaseFrame.phase_for_ready {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (proved : frame.ProvesPhase)
    (allowed : Entry → Prop) (ready : ∀ entry, allowed entry → frame.ReadyFor entry) :
    frame.ProvesPhaseFor allowed := by
  intro entry outcome legal
  exact proved entry outcome (ready entry legal outcome)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private lemma original_affine_phase_on_loaded_row
    (external : Reference.Index)
    {History : Type} [historyFinite : Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) :
    (@literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear external).ProvesPhaseFor
      (@AffineEntryReady base capacity scalarWidth empty params within odd nontrivial services
        data History) := by
  apply MeasuredPhaseFrame.phase_for_ready
  · exact @original_paid_phase_at_position base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external
  · intro entry legal
    exact @actual_paid_head_ready base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data external History historyFinite state clear entry legal

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
