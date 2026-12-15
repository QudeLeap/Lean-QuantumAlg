/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Proposition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Start
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Finish

/-! # The original affine row advances the phase using its own paid measured operator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] literal_affine_phase_frame MeasuredPhaseFrame.Agrees
  MeasuredPhaseFrame.FieldAgrees

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private lemma literal_affine_phase_agreement
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index) :
    (@literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear external).Agrees := by
  apply MeasuredPhaseFrame.agrees_of_fields
  · exact @literal_affine_phase_operator_agrees base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external
  · exact @literal_affine_phase_start_agrees base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external
  · exact @literal_affine_phase_stop_agrees base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external
  · exact @literal_affine_phase_weight_agrees base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external

private def MeasuredPhaseFrame.ProvesPhase {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) : Prop :=
  ∀ entry outcome, frame.valid entry outcome → frame.Conclusion entry outcome

private lemma MeasuredPhaseFrame.proves_phase_of_agreement {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (agrees : frame.Agrees) :
    frame.ProvesPhase := by
  intro entry outcome ready
  exact frame.conclusion_of_agreement agrees entry outcome ready

private lemma original_paid_phase_at_position
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index) :
    (@literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear
      external).ProvesPhase := by
  apply MeasuredPhaseFrame.proves_phase_of_agreement
  exact @literal_affine_phase_agreement base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
