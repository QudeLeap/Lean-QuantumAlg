/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Weight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReindexKernel

/-! # The exact reindexed actual record law computes the normalized test's event weight -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private lemma paired_kernel_event_weight
    {Original Returned Frequency Mask : Type}
    [Fintype Original] [Fintype Returned] [Fintype Frequency] [Fintype Mask]
    {R : Register} (decideOriginal : DecidableEq Original)
    (original : Original) (test : NormalizedVector R) (pulled : Effect R)
    (actual : MeasuredColumnBlocks Original Returned (Frequency × Mask)
      (@ExecutionState.ofValue Original _ R decideOriginal original (DensityOperator.ofPure test)))
    (event : Frequency → Bool) (observed : Returned → Effect R)
    (weight : actual.output.effectWeight observed = pulled.weight (DensityOperator.ofPure test))
    (reads : ∀ frequency mask,
      observed (actual.record original (frequency, mask)) = recordEventEffect R event frequency) :
    HilbertOperator.quadraticWeight pulled.matrix test =
      HilbertOperator.quadraticWeight
        (recordedEventMatrix event (fun frequency mask => actual.operator original (frequency,
          mask)))
        test := by
  refine @paired_return_quadratic Original Frequency Mask Returned _ _ _ _ actual.decide R
    decideOriginal original test actual.output pulled
    (fun source frequency mask => actual.record source (frequency, mask))
    (fun source frequency mask => actual.operator source (frequency, mask))
    observed event reads weight ?_
  intro result
  refine (actual.actual result).trans (Finset.sum_congr rfl fun source _ => ?_)
  rw [Fintype.sum_prod_type]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
