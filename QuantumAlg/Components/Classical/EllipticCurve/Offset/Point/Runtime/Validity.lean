/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Semantics
import all QuantumAlg.Util.EllipticCurve.Order

/-!
# Valid nonzero offsets from the original elliptic-curve input

The actual stored order is the prime subgroup order of the original finite
generator. Every uniform source bit string therefore produces the stated
nonzero modular offset and a nonidentity scalar multiple of that same generator.
These facts interpret the executed sampler and complete scalar program; they
do not choose a sampler outcome or add executable certificate inputs.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution ClassicalAlgorithms.EllipticCurve
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {width capacity : Nat}

/-- The actual native sampled scalar equals the specified nonzero modular reduction. -/
lemma sampledScalar_toNat (order : CShape.Word (capacity + 1))
    (sample : CShape.Value (.bits capacity))
    (atLeastTwo : 2 ≤ order.toNat) (fits : order.toNat ≤ 2 ^ capacity) :
    (sampledScalar order sample).toNat = OffsetSampler.Native.offsetNat order.toNat
      (BitWord.Random.sampleEquiv capacity sample).val :=
  OffsetSampler.Native.arithmeticValue_toNat capacity order
    (OffsetSampler.Native.decodedWord sample) atLeastTwo fits

/-- Each real sample is strictly between zero and the actual original subgroup order. -/
lemma sampledScalar_bounds (order : CShape.Word (capacity + 1))
    (sample : CShape.Value (.bits capacity))
    (atLeastTwo : 2 ≤ order.toNat) (fits : order.toNat ≤ 2 ^ capacity) :
    1 ≤ (sampledScalar order sample).toNat ∧
      (sampledScalar order sample).toNat < order.toNat ∧
      (sampledScalar order sample).toNat < 2 ^ capacity := by
  rw [sampledScalar_toNat order sample atLeastTwo fits]
  exact OffsetSampler.Native.offsetNat_bounds capacity order.toNat
    (BitWord.Random.sampleEquiv capacity sample).val atLeastTwo fits

/-- The original multiplicative representation gives the order of the same additive point. -/
lemma witness_base_order (witness : EllipticCurve.Input.Witness width capacity) :
    addOrderOf witness.instanceData.basePoint.toMathlib = witness.instanceData.subgroupOrder :=
  (affinePoint_addOrderOf_eq_orderOf witness.curve.curve witness.instanceData.basePoint).trans
    witness.instanceData.subgroupOrder_eq_orderOf.symm

/-- No valid sampled scalar maps the original prime-order generator to the identity. -/
lemma sampled_multiple_ne_zero (witness : EllipticCurve.Input.Witness width capacity)
    (order : CShape.Word (capacity + 1)) (sample : CShape.Value (.bits capacity))
    (actualOrder : order.toNat = witness.instanceData.subgroupOrder) :
    (sampledScalar order sample).toNat • witness.instanceData.basePoint.toMathlib ≠ 0 := by
  have atLeastTwo : 2 ≤ order.toNat := by
    rw [actualOrder]
    exact witness.instanceData.subgroupOrder_prime.two_le
  have fits : order.toNat ≤ 2 ^ capacity := by
    rw [actualOrder]
    exact witness.order_le_capacity
  have bounds := sampledScalar_bounds order sample atLeastTwo fits
  apply nsmul_ne_zero_of_lt_addOrderOf
  · exact Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one bounds.1)
  · exact bounds.2.1.trans_eq (actualOrder.trans (witness_base_order witness).symm)

variable {model : ExecutionModel} [BitWord.Selected model] {environment : model.Environment}
  {ctx : RuntimeCtx model.kind}

/-- The complete actual sampling record writes precisely the specified modular offset point. -/
lemma into_valid_sampleRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store ctx × model.HiddenState) × (into (model := model) input output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) input output).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
            (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        let order := (before.1.read (EllipticCurve.Input.orderRef input)).toNat
        let offset := OffsetSampler.Native.offsetNat order
          (BitWord.Random.sampleEquiv capacity sample).val
        (step before sample).1.1 = before.1.write output
          (CShape.unpackEllipticCurvePoint width (encodePoint witness.curve
            (offset • witness.instanceData.basePoint.toMathlib))) ∧
          1 ≤ offset ∧ offset < order ∧ offset < 2 ^ capacity ∧
          offset • witness.instanceData.basePoint.toMathlib ≠ 0 := by
  obtain ⟨step, equation, correct⟩ := into_sampleRecord (model := model)
    (environment := environment) witness input output
  refine ⟨step, equation, ?_⟩
  intro before sample validInput
  have actualOrder : (before.1.read (EllipticCurve.Input.orderRef input)).toNat =
      witness.instanceData.subgroupOrder :=
    EllipticCurve.Input.valid_order witness validInput
  have atLeastTwo : 2 ≤ (before.1.read (EllipticCurve.Input.orderRef input)).toNat := by
    rw [actualOrder]
    exact witness.instanceData.subgroupOrder_prime.two_le
  have fits : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ 2 ^ capacity := by
    rw [actualOrder]
    exact witness.order_le_capacity
  have scalarValue := sampledScalar_toNat
    (before.1.read (EllipticCurve.Input.orderRef input)) sample atLeastTwo fits
  have storeValue := correct before sample validInput
  simp only [sampledPoint, scalarValue] at storeValue
  have bounds := OffsetSampler.Native.offsetNat_bounds capacity
    (before.1.read (EllipticCurve.Input.orderRef input)).toNat
    (BitWord.Random.sampleEquiv capacity sample).val atLeastTwo fits
  have nonzero := sampled_multiple_ne_zero witness
    (before.1.read (EllipticCurve.Input.orderRef input)) sample actualOrder
  rw [scalarValue] at nonzero
  exact ⟨storeValue, bounds.1, bounds.2.1, bounds.2.2, nonzero⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
