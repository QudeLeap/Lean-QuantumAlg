/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Observed.Steps
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.WindowStep

/-! # The actual paid window law supplies every admitted branch and Reference index -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)

-- Specialize the actual paid step to the original large-order window condition.
private lemma sparse_observed_paid_steps
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (legal : @rawOffsetDomain capacity scalarWidth witness offset)
    (sameModulus : Arithmetic.Sparse.modulus params = witness.curve.field.modulus)
    (large : @FirstWindowLargeOrder capacity scalarWidth witness) :
    SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness offset := by
  intro branch good external
  exact @literal_sparse_phase_and_rows base capacity scalarWidth empty params within odd
    nontrivial services environment Reference witness offset branch sameModulus large legal
    good external

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
