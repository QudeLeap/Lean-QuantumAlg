/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Born
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.GoodFiber
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass

/-! # The calibrated payoff from the coherent effect at a loaded offset. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

private lemma calibrated_payoff_of_retry_effect {capacity scalarWidth : Nat}
    {Reference : Register} (witness : Input.Witness capacity scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (reference : NormalizedVector Reference)
    (measured : Effect ((Geometry.branchRegister (scalarWidth + 4)).prod Reference)) :
    let width := Nat.add scalarWidth 4
    let problem := ECDLP.Canonical.problem witness.instanceData
    let seed := witness.instanceData.basePoint.toGroupPoint ^
      (Window.Source.rawOffsetAffineData witness offset).1
    let event := recoverableEvent (order := problem.order) width secret.secret
    let ideal := branchEffect width (groupRegister width problem seed)
      (groupLabel width problem seed) event Reference
    (∀ left right : ((Geometry.branchRegister width).prod Reference).Index,
      left.1 ∈ actualAdmissibleBranches witness offset →
      right.1 ∈ actualAdmissibleBranches witness offset →
      measured.matrix left right = ideal.matrix left right) →
    Factory.Prepared.calibratedPayoff witness offset ≤
      measured.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) := by
  intro width problem seed event ideal sameMatrix
  exact Sampling.recoverablePayoff_le_weight_of_good_matrix witness secret seed reference
    measured sameMatrix

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
