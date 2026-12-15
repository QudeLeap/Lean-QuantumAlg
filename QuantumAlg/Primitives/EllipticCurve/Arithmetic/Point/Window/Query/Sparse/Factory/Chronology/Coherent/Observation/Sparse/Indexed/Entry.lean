/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source

/-! # The actual indexed sparse entry has all paid rows for its remaining schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

private def SparseIndexedEntryReady (base : RuntimeCtx .quantum)
    (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
    (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (index : WindowIndex (Nat.add scalarWidth 4))
    (rest : ScheduledWindowSuffix scalarWidth)
    (store : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : Prop :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let indices := @List.cons (WindowIndex (Nat.add scalarWidth 4)) index rest
  @SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset indices store

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
