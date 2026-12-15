/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Continuation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerifiedWeight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Acceptance
import all QuantumAlg.Core.Execution.Instrument.Observation

/-! # A lower bound on recovery mass passes through the paid verifier -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def sparseRecoveryEffect {ctx : RuntimeCtx .quantum} {width order : Nat}
    {Reference : Register} (secret : ZMod order)
    (results : BitPosition width → CWriteRef ctx (.finite 2)) :
    Store ctx → Effect (ctx.register.prod Reference) :=
  recordEventEffect _ (Sampling.recoverableOutcomeEvent secret results)

private def sparseVerificationEffect {ctx : RuntimeCtx .quantum} {Reference : Register}
    (accepted : CWriteRef ctx .bit) : Store ctx → Effect (ctx.register.prod Reference) :=
  recordEventEffect _ (Sampling.acceptedRead accepted)

private def QuarterBound {base post : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    (code : Circuit (Call.Control.model services) base post)
    (observed : Store post → Effect (post.register.prod Reference)) : Prop :=
  state.mass * (1 / 4 : ℝ) ≤
    (code.execute environment Reference state).effectWeight (fun entry => observed entry.1)

private lemma quarter_through_verification {base sampled post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (environment : (Call.Control.model services).Environment)
    (state : State base Reference (services.HiddenState × History))
    (first : Circuit (Call.Control.model services) base sampled)
    (verify : Circuit (Call.Control.model services) sampled post)
    (recoverable : Store sampled → Effect (sampled.register.prod Reference))
    (accepted : Store post → Effect (post.register.prod Reference))
    (floor : QuarterBound environment state first recoverable)
    (inclusion :
      let returned := first.execute environment Reference state
      returned.effectWeight (fun entry => recoverable entry.1) ≤
        (verify.execute environment Reference returned).effectWeight (fun entry =>
          accepted entry.1)) : QuarterBound environment state (first.seq verify) accepted := by
  unfold QuarterBound
  rw [Factory.Prepared.continuation_store_effectWeight first verify environment state accepted]
  exact floor.trans inclusion

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
