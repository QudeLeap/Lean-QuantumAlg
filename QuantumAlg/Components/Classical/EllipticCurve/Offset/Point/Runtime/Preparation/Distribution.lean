/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Validity
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Distribution

/-!
# Exact actual offset distribution alongside the original-point tables

One chosen complete sample record carries the real original G/negative-Q
tables, every original caller read, and the actual raw offset. Its marginal
law is the full remainder pushforward of all native source bits. No sample is
discarded and no independently witnessed point is substituted into execution.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {width capacity : Nat}

/-- Pushing the full actual source through the computed point gives the exact remainder law. -/
lemma uniformBits_map_rawOffset (witness : EllipticCurve.Input.Witness width capacity)
    (order : CShape.Word (capacity + 1))
    (actualOrder : order.toNat = witness.instanceData.subgroupOrder) :
    (BitWord.Random.uniformBits capacity).map
        (fun sample => CShape.unpackEllipticCurvePoint width (sampledPoint witness order sample)) =
      (ModuloSamplerProbe.moduloPMF (2 ^ capacity) (witness.instanceData.subgroupOrder - 1)
        (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
        (by have := witness.order_le_capacity; omega)).map
          (fun index => rawOffset witness (1 + index.val)) := by
  have source := congrArg (fun law : PMF Nat => law.map (rawOffset witness))
    (OffsetSampler.Native.uniformBits_map_offset capacity witness.instanceData.subgroupOrder
      witness.instanceData.subgroupOrder_prime.two_le witness.order_le_capacity)
  rw [PMF.map_comp, PMF.map_comp] at source
  have values : (fun sample => CShape.unpackEllipticCurvePoint width
      (sampledPoint witness order sample)) =
      (fun sample => rawOffset witness (OffsetSampler.Native.offsetNat order.toNat
        (BitWord.Random.sampleEquiv capacity sample).val)) := by
    funext sample
    exact (sampledPoint_valid witness order sample actualOrder).1
  rw [values]
  rw [actualOrder]
  exact source

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- One actual record jointly proves the original tables, legal raw offset and its full PMF. -/
lemma code_distributionRecord (baseCount : Nat)
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (large : 3 < witness.instanceData.subgroupOrder) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store (post ctx width baseCount) × model.HiddenState) ×
          (code (model := model) baseCount input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (code (model := model) baseCount input).execute environment Reference state =
          Eq.mp
            (congrArg (fun register : Register => ExecutionState
              (Store (post ctx width baseCount) ×
                (model.HiddenState × (History × (code (model := model) baseCount input).Path)))
              (Register.prod register Reference)) (post_register ctx width baseCount).symm)
            ((kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
              (fun entry =>
                let result := step (entry.1.1, entry.1.2.1) entry.2
                (result.1.1, (result.1.2, (entry.1.2.2, result.2)))))) ∧
      (∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        let scalar := OffsetSampler.Native.offsetNat witness.instanceData.subgroupOrder
          (BitWord.Random.sampleEquiv capacity sample).val
        WindowTables.Outer.Preparation.Signed.Constants (tableFrame ctx width baseCount)
            witness.curve (step before sample).1.1 ∧
          WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
            (tableFrame ctx width baseCount) witness.instanceData.basePoint
            witness.instanceData.targetPoint (step before sample).1.1 ∧
          (step before sample).1.1.read (offsetRead ctx width baseCount) =
            rawOffset witness scalar ∧
          1 ≤ scalar ∧ scalar < witness.instanceData.subgroupOrder ∧ scalar < 2 ^ capacity ∧
          scalar • witness.instanceData.basePoint.toMathlib ≠ 0 ∧
          ∀ {shape : CShape} (observed : CInputRef ctx shape),
            (step before sample).1.1.read (originalInput baseCount observed) =
              before.1.read observed) ∧
      ∀ (before : Store ctx × model.HiddenState),
        EllipticCurve.Input.valid witness (before.1.read input) →
        (BitWord.Random.uniformBits capacity).map
            (fun sample => (step before sample).1.1.read (offsetRead ctx width baseCount)) =
          (ModuloSamplerProbe.moduloPMF (2 ^ capacity) (witness.instanceData.subgroupOrder - 1)
            (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
            (by have := witness.order_le_capacity; omega)).map
              (fun index => rawOffset witness (1 + index.val)) := by
  obtain ⟨step, equation, correct⟩ :=
    code_sampleRecord (model := model) baseCount witness input environment large
  refine ⟨step, equation, ?_, ?_⟩
  · intro before sample validInput
    have actualOrder : (before.1.read (EllipticCurve.Input.orderRef input)).toNat =
        witness.instanceData.subgroupOrder := EllipticCurve.Input.valid_order witness validInput
    have sampleValid := sampledPoint_valid witness
      (before.1.read (EllipticCurve.Input.orderRef input)) sample actualOrder
    have actual := correct before sample validInput
    simp only [actualOrder] at sampleValid
    exact ⟨actual.1, actual.2.1, actual.2.2.1.trans sampleValid.1,
      sampleValid.2.1, sampleValid.2.2.1, sampleValid.2.2.2.1, sampleValid.2.2.2.2,
      actual.2.2.2⟩
  · intro before validInput
    have values : (fun sample => (step before sample).1.1.read (offsetRead ctx width baseCount)) =
        (fun sample => CShape.unpackEllipticCurvePoint width
          (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input)) sample)) := by
      funext sample
      exact (correct before sample validInput).2.2.1
    rw [values]
    exact uniformBits_map_rawOffset witness _ (EllipticCurve.Input.valid_order witness validInput)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
