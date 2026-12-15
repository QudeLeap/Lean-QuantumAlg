/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Initial

/-! # Source observations on the already constructed actual input record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma paired_zero_record_restriction {ctx : RuntimeCtx .quantum}
    {scalarWidth : Nat} {History : Type} [Fintype History] {Reference : Register}
    (original : Store ctx × History) (basis : ctx.register.Index)
    (reference : NormalizedVector Reference) :
    (pairedZeroRecord (scalarWidth := scalarWidth) original basis reference).forgetReferenceFrame =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) original
        (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis)
          reference)) := by
  unfold pairedZeroRecord purePairedRecord
  apply window_source_forget_ket_frame

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Frame Reference : Register}
  {History : Type} [Fintype History]
  (code : Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment)
  (original : Store ctx × (services.HiddenState × History))
  (basis : ctx.register.Index) (event : Store ctx → Bool)

private abbrev originalWindowDensity (reference : NormalizedVector Reference) :=
  DensityOperator.ofPure (NormalizedVector.prodTensor
    (NormalizedVector.ket (R := ctx.register) basis) reference)

private lemma window_event_of_restriction
    (reference : NormalizedVector Reference) (natural : WindowReferenceTrace environment code)
    (start : KernelStart (ctx := ctx) (services := services) (Frame := Frame)
      (Reference := Reference) (History := History))
    (erase : start.forgetReferenceFrame =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) original
        (originalWindowDensity (ctx := ctx) basis reference)) :
    (code.execute environment (Frame.prod Reference) start).effectWeight
        (sourceKernelEffect (Frame := Frame) (Reference := Reference) (History := History)
          code event) =
      (code.effectPullback environment Reference (fun returned =>
        recordEventEffect (ctx.register.prod Reference) event returned.1) original).weight
          (originalWindowDensity (ctx := ctx) basis reference) := by
  have traced := natural Reference Frame start
  have observed := window_source_actualStoreEvent_forget code environment start event traced
  unfold storeEffectWeight at observed
  rw [erase] at observed
  exact observed.symm.trans ((Circuit.effectWeight_execute code environment Reference _ _).trans
    (ExecutionState.effectWeight_ofValue_decision (Classical.decEq _) original
      (originalWindowDensity (ctx := ctx) basis reference) _))

/-- Compose the slice, single-record weight, pullback, execution, and restriction equalities. -/
private lemma restricted_source_effect_weight_eq {Value : Type}
    {slice full initial pulled executed restricted : Value}
    (sliced : slice = full) (single : initial = full) (weights : pulled = initial)
    (execute : pulled = executed) (restriction : executed = restricted) : slice = restricted :=
  sliced.trans (single.symm.trans (weights.symm.trans (execute.trans restriction)))

private lemma literal_window_restricted_source_effect
    (run : KernelStart (ctx := ctx) (services := services) (Frame := Frame)
      (Reference := Reference) (History := History) →
      KernelDone (Frame := Frame) (Reference := Reference) (History := History) code)
    (start : NormalizedVector Reference →
      KernelStart (ctx := ctx) (services := services) (Frame := Frame)
        (Reference := Reference) (History := History))
    (back : PullsBack run) (source : NormalizedVector Frame)
    (agrees : ∀ reference : NormalizedVector Reference,
      run (windowBasisRecord original basis source reference) =
        code.execute environment (Frame.prod Reference) (start reference))
    (natural : WindowReferenceTrace environment code)
    (erase : ∀ reference, (start reference).forgetReferenceFrame =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) original
        (originalWindowDensity (ctx := ctx) basis reference)) :
    ∃ pulled : Store ctx × (services.HiddenState × History) →
        Effect (ctx.register.prod (Frame.prod Reference)),
      (∀ input, (run input).effectWeight (sourceKernelEffect
        (Frame := Frame) (Reference := Reference) (History := History) code event) =
          input.effectWeight pulled) ∧
      ∀ reference : NormalizedVector Reference,
        ((pulled original).basisSliceEffect basis).weight (DensityOperator.ofPure
          (NormalizedVector.prodTensor source reference)) =
        (code.effectPullback environment Reference (fun returned =>
          recordEventEffect (ctx.register.prod Reference) event returned.1) original).weight
            (originalWindowDensity (ctx := ctx) basis reference) := by
  let observed := sourceKernelEffect (Frame := Frame) (Reference := Reference)
    (History := History) code event
  obtain ⟨pulled, weights⟩ := back observed
  refine ⟨pulled, weights, fun reference => ?_⟩
  let before := NormalizedVector.prodTensor source reference
  let tensor := NormalizedVector.prodTensor (NormalizedVector.ket basis) before
  let started := windowBasisRecord original basis source reference
  have slice := Effect.basisSliceEffect_weight_of_pure (pulled original) basis before tensor
    (fun _ _ => NormalizedVector.prodTensor_apply _ _ _)
  have single := ExecutionState.effectWeight_ofValue_decision (Classical.decEq _) original
    (DensityOperator.ofPure tensor) pulled
  have execute := congrArg (fun state => state.effectWeight observed) (agrees reference)
  have restricted := window_event_of_restriction code environment original basis event reference
    natural (start reference) (erase reference)
  exact restricted_source_effect_weight_eq slice single (weights started) execute restricted

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
