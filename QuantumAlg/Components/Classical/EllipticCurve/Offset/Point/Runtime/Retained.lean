/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources

/-!
# Complete fresh-output offset preparation

The actual retained allocation supplies the output cell separately from every
original input. Its stochastic record includes the paid sampler, scalar fold
and unpack, preserves every original structural input on valid input, and
retains all reference correlations and actual service histories. The fresh
output remains charged throughout every resident and auxiliary space bound.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {environment : model.Environment}
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- Actual fresh retention wraps the same full sample record without changing its sample law. -/
lemma retained_sampleRecord (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store (resultCtx ctx width) × model.HiddenState) ×
          (retained (model := model) input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) input).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
            (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        (step before sample).1.1 =
          (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
            ctx.canonicalFreshKey_fresh).write (resultRef ctx width)
            (CShape.unpackEllipticCurvePoint width
              (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input))
                sample)) := by
  let liftedInput := input.underRetained ctx.canonicalFreshKey
    (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh
  obtain ⟨innerStep, equation, correct⟩ := into_sampleRecord (model := model)
    (environment := environment) witness liftedInput (resultRef ctx width)
  let step := fun (before : Store ctx × model.HiddenState)
      (sample : CShape.Value (.bits capacity)) =>
    let result := innerStep
      (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
        ctx.canonicalFreshKey_fresh, before.2) sample
    (result.1, ((), result.2))
  refine ⟨step, ?_, ?_⟩
  · intro reference history historyFinite initial
    change (Circuit.seq (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh)
      (into (model := model) liftedInput (resultRef ctx width))).execute
        environment reference initial = _
    rw [Circuit.execute_seq, equation, Circuit.execute_retain]
    dsimp only [State.mapHistory, State.retain]
    erw [kernelChoice_mapClassical (R := Register.prod ctx.register reference)
      (afterMap := Classical.decEq _)]
    erw [ExecutionState.executionState_mapClassical_comp_instances
        (R := Register.prod ctx.register reference) (result := inferInstance),
      ExecutionState.executionState_mapClassical_comp_instances
        (R := Register.prod ctx.register reference) (result := inferInstance)]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro before sample validInput
    have validLifted : EllipticCurve.Input.valid witness
        ((before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
          ctx.canonicalFreshKey_fresh).read liftedInput) := by
      rw [Store.read_pushRetained_underRetained]
      exact validInput
    have result := correct
      (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
        ctx.canonicalFreshKey_fresh, before.2) sample validLifted
    have orderLifted :
        (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
          ctx.canonicalFreshKey_fresh).read (EllipticCurve.Input.orderRef liftedInput) =
            before.1.read (EllipticCurve.Input.orderRef input) := by
      change (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
        ctx.canonicalFreshKey_fresh).read
          ((EllipticCurve.Input.orderRef input).underRetained ctx.canonicalFreshKey
            (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh) = _
      exact Store.read_pushRetained_underRetained _ _ _ _ _
    rw [orderLifted] at result
    exact result

/-- The actual fresh output record preserves every original structural input value. -/
lemma retained_sampleRecord_frame (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store (resultCtx ctx width) × model.HiddenState) ×
          (retained (model := model) input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (retained (model := model) input).execute environment Reference state =
          (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
            (fun entry =>
              let result := step (entry.1.1, entry.1.2.1) entry.2
              (result.1.1, (result.1.2, (entry.1.2.2, result.2))))) ∧
      (∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        (step before sample).1.1 =
          (before.1.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
            ctx.canonicalFreshKey_fresh).write (resultRef ctx width)
            (CShape.unpackEllipticCurvePoint width
              (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input))
                sample))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        ∀ {shape : CShape} (other : CInputRef ctx shape),
          (step before sample).1.1.read (other.underRetained ctx.canonicalFreshKey
            (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh) =
              before.1.read other := by
  obtain ⟨step, equation, correct⟩ := retained_sampleRecord (model := model)
    (environment := environment) witness input
  refine ⟨step, equation, correct, ?_⟩
  intro before sample validInput shape other
  rw [correct before sample validInput]
  exact (Store.read_write_of_not_mem_storageKeys _ (resultRef ctx width) _ _
    (CInputRef.fresh_not_mem_storageKeys_underRetained other ctx.canonicalFreshKey
      (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh)).trans
        (Store.read_pushRetained_underRetained before.1 ctx.canonicalFreshKey
          (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh other)

/-- Fresh output allocation preserves every paid event of the actual preparation. -/
lemma retained_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (retained (model := model) input).Path) :
    (retained (model := model) input).resourcePool path ≤ envelope model width capacity := by
  let continuation := into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width)
  have trace := Circuit.eventTrace_retain_seq (model := model) (start := ctx)
    ctx.canonicalFreshKey (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh
    continuation path
  refine (congrArg ResourcePool.ofList trace).le.trans ?_
  exact into_pool_le (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width) path.2

/-- The fresh output has the same serial native-duration allowance as its actual body. -/
lemma retained_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (duration : Resource.Event model → Nat)
    (path : (retained (model := model) input).Path) :
    (retained (model := model) input).depth duration path ≤
      depthBound duration width capacity := by
  change 0 + _ ≤ _
  rw [zero_add]
  exact into_depth_le _ _ duration path.2

/-- The fresh raw point, all live scratch and the complete original caller remain charged. -/
lemma retained_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (retained (model := model) input).Path) :
    (retained (model := model) input).peakResidentSpace path ≤
      scratchSpace model.kind width capacity +
        SpacePool.ofShape (PointEquality.RawPointShape width) + ctx.residentSpace := by
  let inner := resultCtx ctx width
  let continuation := into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width)
  have entered : (Circuit.retain (model := model) ctx ctx.canonicalFreshKey
      (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh).peakResidentSpace path.1 ≤
        inner.residentSpace := by
    change SpacePool.max ctx.residentSpace (SpacePool.max inner.residentSpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (fun axis => Nat.le_add_left _ _) le_rfl
  have whole := Circuit.peakResidentSpace_seq
    (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) continuation path
  refine whole.le.trans ?_
  have bound := SpacePool.max_le
    (entered.trans (fun axis => Nat.le_add_left (inner.residentSpace axis)
      (scratchSpace model.kind width capacity axis))) (into_resident_le _ _ path.2)
  intro axis
  simpa only [inner, resultCtx, continuation, RuntimeCtx.residentSpace_addRetained,
    Pi.add_apply, Nat.add_assoc] using bound axis

/-- Auxiliary space also includes the fresh raw output and all original caller ownership. -/
lemma retained_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (retained (model := model) input).Path) :
    (retained (model := model) input).peakAuxiliarySpace path ≤
      scratchSpace model.kind width capacity +
        SpacePool.ofShape (PointEquality.RawPointShape width) + ctx.auxiliarySpace := by
  let inner := resultCtx ctx width
  let continuation := into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width)
  have entered : (Circuit.retain (model := model) ctx ctx.canonicalFreshKey
      (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh).peakAuxiliarySpace path.1 ≤
        inner.auxiliarySpace := by
    change SpacePool.max ctx.auxiliarySpace (SpacePool.max inner.auxiliarySpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (fun axis => Nat.le_add_left _ _) le_rfl
  have whole := Circuit.peakAuxiliarySpace_seq
    (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) continuation path
  refine whole.le.trans ?_
  have bound := SpacePool.max_le
    (entered.trans (fun axis => Nat.le_add_left (inner.auxiliarySpace axis)
      (scratchSpace model.kind width capacity axis))) (into_auxiliary_le _ _ path.2)
  intro axis
  simpa only [inner, resultCtx, continuation, RuntimeCtx.auxiliarySpace_addRetained,
    Pi.add_apply, Nat.add_assoc] using bound axis

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
