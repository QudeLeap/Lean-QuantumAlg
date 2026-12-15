/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Semantics

/-!
# Mathematical interpretation of the same returned raw offset

These proof-side values describe the actual paid scalar result. They neither
construct executable code nor choose a different point. Every source outcome
gives a bounded nonzero scalar and a nonidentity multiple of the original G.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {width capacity : Nat}

/-- The raw encoding of a specified scalar multiple is used only to state the actual output law. -/
def rawOffset (witness : EllipticCurve.Input.Witness width capacity) (scalar : Nat) :
    CShape.Value (PointEquality.RawPointShape width) :=
  CShape.unpackEllipticCurvePoint width
    (encodePoint witness.curve (scalar • witness.instanceData.basePoint.toMathlib))

/-- Each actual sample has the same modular value, in-range scalar, and nonidentity point. -/
lemma sampledPoint_valid (witness : EllipticCurve.Input.Witness width capacity)
    (order : CShape.Word (capacity + 1)) (sample : CShape.Value (.bits capacity))
    (actualOrder : order.toNat = witness.instanceData.subgroupOrder) :
    let scalar := OffsetSampler.Native.offsetNat order.toNat
      (BitWord.Random.sampleEquiv capacity sample).val
    CShape.unpackEllipticCurvePoint width (sampledPoint witness order sample) =
      rawOffset witness scalar ∧
      1 ≤ scalar ∧ scalar < order.toNat ∧ scalar < 2 ^ capacity ∧
      scalar • witness.instanceData.basePoint.toMathlib ≠ 0 := by
  have atLeastTwo : 2 ≤ order.toNat := by
    rw [actualOrder]
    exact witness.instanceData.subgroupOrder_prime.two_le
  have fits : order.toNat ≤ 2 ^ capacity := by
    rw [actualOrder]
    exact witness.order_le_capacity
  have value := sampledScalar_toNat order sample atLeastTwo fits
  have bounds := sampledScalar_bounds order sample atLeastTwo fits
  have nonzero := sampled_multiple_ne_zero witness order sample actualOrder
  rw [value] at bounds nonzero
  refine ⟨?_, bounds.1, bounds.2.1, bounds.2.2, nonzero⟩
  unfold sampledPoint rawOffset
  rw [value]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
