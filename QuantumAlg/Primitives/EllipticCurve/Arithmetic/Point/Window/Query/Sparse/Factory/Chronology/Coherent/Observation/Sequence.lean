/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Telescope
import all QuantumAlg.Core.Base.Gate.Effect.FixedInput
import all QuantumAlg.Core.Execution.Circuit.Support

/-! # One mathematical effect of the complete paired source, before its actual record sequence -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  (window : WindowIndex totalBits →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)
  (Reference : Register) (fed : WindowStepState window Reference)
  (observed : ∀ index (History : Type) [Fintype History], PullsBack (fed index History))

include observed in
private lemma fed_window_sequence_pullback (indices : List (WindowIndex totalBits)) :
    ∀ (History : Type) [Fintype History],
      PullsBack (fedWindowSequence window environment Reference fed indices History) := by
  induction indices with
  | nil =>
      intro History _
      exact pullsBack_circuit (sequenceCode window []) environment Reference (History := History)
  | cons index rest ih =>
      intro History _
      let H := History × (window index).Path
      have regroup := grouped_history_pullback (ctx := ctx) (Reference := Reference)
        (Hidden := services.HiddenState) (History := History) (First := (window index).Path)
        (Last := (sequenceCode window rest).Path)
      intro effects
      obtain ⟨afterTail, register⟩ := regroup effects
      obtain ⟨afterHead, tail⟩ := ih H afterTail
      obtain ⟨pulled, head⟩ := observed index History afterHead
      refine ⟨pulled, fun input => ?_⟩
      let current := fed index History input
      exact (register (fedWindowSequence window environment Reference fed rest H current)).trans
        ((tail current).trans (head input))

private lemma source_slice_effect_exists {Original Returned : Type}
    [Fintype Original] [Fintype Returned] {Physical Source Output : Register}
    (run : ExecutionState Original (Physical.prod Source) → ExecutionState Returned Output)
    (back : PullsBack run) (decide : DecidableEq Original) (original : Original)
    (label : Physical.Index) (observable : Returned → Effect Output) :
    ∃ measured : Effect Source, ∀ source : NormalizedVector Source,
      measured.weight (DensityOperator.ofPure source) =
        (run (@ExecutionState.ofValue Original _ (Physical.prod Source) decide original
          (DensityOperator.ofPure (NormalizedVector.prodTensor
            (NormalizedVector.ket label) source)))).effectWeight observable := by
  obtain ⟨pulled, weights⟩ := back observable
  refine ⟨Effect.basisSliceEffect (pulled original) label, fun source => ?_⟩
  let input := NormalizedVector.prodTensor (NormalizedVector.ket label) source
  let state := @ExecutionState.ofValue Original _ (Physical.prod Source) decide original
    (DensityOperator.ofPure input)
  exact (Effect.basisSliceEffect_weight_of_pure (pulled original) label source input
    (fun _ _ => NormalizedVector.prodTensor_apply _ _ _)).trans
    ((ExecutionState.effectWeight_ofValue_decision decide original
      (DensityOperator.ofPure input) pulled).symm.trans (weights state).symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
