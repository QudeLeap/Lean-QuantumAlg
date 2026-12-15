/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Actual.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.KernelTest

/-! # The exact reindexed actual kernel supplies a same-mask polarization test -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

private structure PairNumericalColumns {width : Nat} {R Output Reference : Register}
    (Mask : Type) [Fintype Mask]
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (operator : Branch width → Mask → HilbertOperator R) where
  arithmetic : Branch width → Mask → ℂ
  label : Branch width → Mask → BranchIndex width Reference → R.Index
  columns : ∀ row, row = left ∨ row = right →
    RecordedFourierColumn basis operator arithmetic label row
  normalized : ∀ frequency, ∑ mask, ‖arithmetic frequency mask‖ ^ 2 = 1
  fiber : ∀ row column, (row = left ∨ row = right) → (column = left ∨ column = right) →
    ∀ frequency mask, event frequency = true →
      (label frequency mask row = label frequency mask column ↔
        evaluate row.1 = evaluate column.1 ∧ row.2 = column.2)

private def actual_pair_test_from_recorded_kernel
    {Original Returned Mask : Type} [Fintype Original] [Fintype Returned] [Fintype Mask]
    {R Output Reference : Register} {width : Nat}
    (choose : DecidableEq Original) (source : Original) (test : NormalizedVector R)
    (physical : Effect R)
    (actual : MeasuredColumnBlocks Original Returned (Branch width × Mask)
      (@ExecutionState.ofValue Original _ R choose source (DensityOperator.ofPure test)))
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (basis : BranchIndex width Reference → R.Index) (left right : BranchIndex width Reference)
    (observed : Returned → Effect R)
    (observesWeight : actual.output.effectWeight observed =
      physical.weight (DensityOperator.ofPure test))
    (observesResult : ∀ frequency mask,
      observed (actual.record source (frequency, mask)) = recordEventEffect R event frequency)
    (numerical : PairNumericalColumns Mask evaluate event basis left right
      (fun frequency mask => actual.operator source (frequency, mask))) :
    ActualPairTest Mask evaluate event basis left right physical test where
  operator frequency mask := actual.operator source (frequency, mask)
  arithmetic := numerical.arithmetic
  label := numerical.label
  weight := paired_kernel_event_weight choose source test physical actual event observed
    observesWeight observesResult
  columns := numerical.columns
  normalized := numerical.normalized
  fiber := numerical.fiber

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
