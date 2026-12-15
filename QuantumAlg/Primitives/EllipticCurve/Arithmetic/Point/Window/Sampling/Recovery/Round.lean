/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame

/-! # One actual paid sparse round with the original borrowed input and retained outcomes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) (services : ClassicalOracleModel)

private abbrev originalPreparedRead {shape : CShape} (input : CInputRef base shape) :=
  Factory.Prepared.originalInput base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty input

private abbrev originalRetainedRead {shape : CShape} (input : CInputRef base shape) :=
  MeasurementCells.liftInput 2 (originalPreparedRead base capacity scalarWidth empty input)
    (2 * (scalarWidth + 4) + 1)

private abbrev reserveWindowResults :=
  MeasurementCells.allocate (model := Call.Control.model services)
    (chronologicalPreparedContext base capacity scalarWidth empty) 2
    (2 * (scalarWidth + 4) + 1)

private abbrev sparseMeasuredWindows :=
  Sampling.sequenceCode
    (chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial services)
    (Sampling.schedule (scalarWidth + 4))

private def sparseMeasuredContinuation :
    Circuit (Call.Control.model services)
      (chronologicalPreparedContext base capacity scalarWidth empty)
      (chronologicalRetainedContext base capacity scalarWidth empty) :=
  (reserveWindowResults base capacity scalarWidth empty services).seq
    (sparseMeasuredWindows base capacity scalarWidth empty params within odd nontrivial services)

private abbrev roundResults :=
  retainedWindowResults (chronologicalPreparedContext base capacity scalarWidth empty)
    (scalarWidth + 4)

private def sparseRoundSampling (input : CInputRef base (Input.shape capacity scalarWidth)) :
    Circuit (Call.Control.model services) base
      (chronologicalRetainedContext base capacity scalarWidth empty) :=
  (Factory.Prepared.code base capacity scalarWidth (SmallOrder.Preparation.windowBaseCount
    scalarWidth) empty services input).seq
      (sparseMeasuredContinuation base capacity scalarWidth empty params within odd nontrivial
        services)

/-- One G1 preparation, the actual paired chronology, and the native stored-order verification. -/
private def sparseVerifiedFirstRound (input : CInputRef base (Input.shape capacity scalarWidth)) :
    Circuit (Call.Control.model services) base
      (Sampling.verificationContext (chronologicalRetainedContext base capacity scalarWidth empty)
        capacity scalarWidth) :=
  (sparseRoundSampling base capacity scalarWidth empty params within odd nontrivial services
    input).seq (Sampling.verifyRetainedOutcomes services
      (originalRetainedRead base capacity scalarWidth empty input)
      (roundResults base capacity scalarWidth empty))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
