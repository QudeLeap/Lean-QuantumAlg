/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Observation.Reference
import all QuantumAlg.Core.Base.Gate.Effect.FixedInput

/-! # Exact observed source weights along one proved literal execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev windowBasisRecord {Record : Type} [Fintype Record] {R Frame Reference : Register}
    (record : Record) (basis : R.Index) (source : NormalizedVector Frame)
    (reference : NormalizedVector Reference) :
    ExecutionState Record (R.prod (Frame.prod Reference)) :=
  @ExecutionState.ofValue Record _ _ (Classical.decEq Record) record
    (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis)
      (NormalizedVector.prodTensor source reference)))

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Frame Reference : Register}
  {History : Type} [Fintype History]
  (code : Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment)
  (original : Store ctx × (services.HiddenState × History))
  (basis : ctx.register.Index) (event : Store ctx → Bool)

private lemma zero_frame_window_event (blank : Frame.Index)
    (reference : NormalizedVector Reference) (natural : WindowReferenceTrace environment code) :
    let start := windowBasisRecord original basis (NormalizedVector.ket blank) reference
    let input := DensityOperator.ofPure (NormalizedVector.prodTensor
      (NormalizedVector.ket basis) reference)
    (code.execute environment (Frame.prod Reference) start).effectWeight
        (fun returned => recordEventEffect (ctx.register.prod (Frame.prod Reference))
          event returned.1) =
      (code.effectPullback environment Reference (fun returned =>
        recordEventEffect (ctx.register.prod Reference) event returned.1) original).weight input
          := by
  intro start input
  have traced := natural Reference Frame start
  have observed := window_source_actualStoreEvent_forget code environment start event traced
  have erased : start.forgetReferenceFrame =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) original input :=
    window_source_forget_ket_frame original (NormalizedVector.ket basis) blank reference
  unfold storeEffectWeight at observed
  rw [erased] at observed
  exact observed.symm.trans ((Circuit.effectWeight_execute code environment Reference _ _).trans
    (ExecutionState.effectWeight_ofValue_decision (Classical.decEq _) original input _))

private abbrev KernelStart :=
  State ctx (Frame.prod Reference) (services.HiddenState × History)

private abbrev KernelDone :=
  State ctx (Frame.prod Reference) (services.HiddenState × (History × code.Path))

private abbrev sourceKernelEffect :=
  fun returned : Store ctx × (services.HiddenState × (History × code.Path)) =>
    recordEventEffect (ctx.register.prod (Frame.prod Reference)) event returned.1

private lemma compose_literal_window_effect_weight {a b c d e f : ℝ}
    (slice : a = b) (singleton : c = b) (weight : d = c)
    (execute : d = e) (erase : e = f) : a = f :=
  slice.trans (singleton.symm.trans (weight.symm.trans (execute.trans erase)))

private lemma literal_window_basis_effect
    (run : KernelStart (ctx := ctx) (services := services) (Frame := Frame)
      (Reference := Reference) (History := History) →
      KernelDone (Frame := Frame) (Reference := Reference) (History := History) code)
    (back : PullsBack run) (source : NormalizedVector Frame) (blank : Frame.Index)
    (agrees : ∀ reference : NormalizedVector Reference,
      run (windowBasisRecord original basis source reference) =
        code.execute environment (Frame.prod Reference)
          (windowBasisRecord original basis (NormalizedVector.ket blank) reference))
    (natural : WindowReferenceTrace environment code) :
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
            (DensityOperator.ofPure (NormalizedVector.prodTensor
              (NormalizedVector.ket basis) reference)) := by
  let observe := sourceKernelEffect (Frame := Frame) (Reference := Reference)
    (History := History) code event
  obtain ⟨pulled, weights⟩ := back observe
  refine ⟨pulled, weights, fun reference =>
    let before := @NormalizedVector.prodTensor Frame Reference source reference
    let tensor :=
      @NormalizedVector.prodTensor ctx.register (Frame.prod Reference)
        (NormalizedVector.ket basis) before
    let started := windowBasisRecord original basis source reference
    let slice := Effect.basisSliceEffect_weight_of_pure (pulled original) basis before tensor
      (fun _ _ => NormalizedVector.prodTensor_apply _ _ _)
    let single := ExecutionState.effectWeight_ofValue_decision (Classical.decEq _) original
      (DensityOperator.ofPure tensor) pulled
    let execute := congrArg (fun state => state.effectWeight observe) (agrees reference)
    let zeroFrame := @zero_frame_window_event ctx services Frame Reference History inferInstance
      code environment original basis event blank reference natural
    compose_literal_window_effect_weight slice single (weights started) execute zeroFrame⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
