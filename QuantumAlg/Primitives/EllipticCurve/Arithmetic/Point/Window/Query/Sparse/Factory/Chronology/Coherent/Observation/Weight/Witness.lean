/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Start
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Telescope

/-! # The same full chronological effect for pure weights and matrix entries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {totalBits : Nat}
  {Frame Reference : Register} {History : Type} [Fintype History]
  (window : WindowIndex totalBits → Circuit (Call.Control.model services) ctx ctx true)
  (environment : (Call.Control.model services).Environment)
  (fed : WindowStepState window (Frame.prod Reference))
  (indices : List (WindowIndex totalBits))
  (record : Store ctx × (services.HiddenState × History))
  (basis : ctx.register.Index) (event : Store ctx → Bool)
  (source : NormalizedVector Frame)
  (start : NormalizedVector Reference →
    State ctx (Frame.prod Reference) (services.HiddenState × History))

private lemma chronological_source_observation
    (back : PullsBack (fedWindowSequence window environment (Frame.prod Reference)
      fed indices History))
    (agrees : ∀ reference, FedSequenceAgrees window environment (Frame.prod Reference)
      fed indices History (windowBasisRecord record basis source reference) (start reference))
    (natural : WindowReferenceTrace environment (sequenceCode window indices))
    (erase : ∀ reference, (start reference).forgetReferenceFrame =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) record
        (originalWindowDensity (ctx := ctx) basis reference)) :
    let code := sequenceCode window indices
    let run := fedWindowSequence window environment (Frame.prod Reference) fed indices History
    ∃ pulled : Store ctx × (services.HiddenState × History) →
        Effect (ctx.register.prod (Frame.prod Reference)),
      (∀ input, (run input).effectWeight
        (sourceKernelEffect (Frame := Frame) (Reference := Reference) (History := History)
          code event) = input.effectWeight pulled) ∧
      ∀ reference : NormalizedVector Reference,
        ((pulled record).basisSliceEffect basis).weight
            (DensityOperator.ofPure (NormalizedVector.prodTensor source reference)) =
          (code.effectPullback environment Reference (fun returned =>
            recordEventEffect (ctx.register.prod Reference) event returned.1) record).weight
              (originalWindowDensity (ctx := ctx) basis reference) := by
  intro code run
  have matching (reference : NormalizedVector Reference) :
      run (windowBasisRecord record basis source reference) =
        code.execute environment (Frame.prod Reference) (start reference) := agrees reference
  exact literal_window_restricted_source_effect code environment record basis event run start
    back source matching natural erase

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
