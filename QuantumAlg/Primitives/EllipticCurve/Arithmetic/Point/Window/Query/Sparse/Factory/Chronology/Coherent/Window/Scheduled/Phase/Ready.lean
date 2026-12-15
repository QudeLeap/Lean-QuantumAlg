/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Head.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MaskFamily
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Head.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative

/-! # Apply the original measured phase to the actual legal paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def AffineEntryReady
    {History : Type}
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History) :
    Prop :=
  let position := @OriginalAffineColumnInputs.position params capacity scalarWidth data
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let operands := actual_affine_division_operand base capacity scalarWidth empty params within
    odd nontrivial services data entry
  @chronologicalDivisionDomain capacity scalarWidth position witness operands

private def MeasuredPhaseFrame.ReadyFor {Entry Outcome : Type} {R : Register}
    (frame : MeasuredPhaseFrame Entry Outcome R) (entry : Entry) : Prop :=
  ∀ outcome, frame.valid entry outcome

private lemma actual_paid_head_ready
    (external : Reference.Index) {History : Type} [historyFinite : Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position)
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History)
    (legal : AffineEntryReady base capacity scalarWidth empty params within odd
      nontrivial services data entry) :
    (@literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear external).ReadyFor
      entry := by
  intro outcome
  let head := @actual_affine_paid_head_domain base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external entry
  exact (head legal).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
