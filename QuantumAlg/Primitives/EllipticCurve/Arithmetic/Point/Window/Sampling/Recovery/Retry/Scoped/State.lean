/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.Attempt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # A common retry state preserves supported reads through the six scoped queries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

open QuantumFourierTransform.Semiclassical.Window

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel)
  (reflection : WindowReflection capacity)
  (source : CInputRef base (Input.shape capacity scalarWidth))

open PreparedReset

/-- The selected ordinal runs the same branch on exactly the same loaded bank. -/
private def selectedRetryAttempts (later : Nat) :
    Circuit (StoredWordInput.model services) base (RetryContext base capacity scalarWidth empty) :=
  let first := scopedFirstVerified base capacity scalarWidth empty params within odd nontrivial
    services reflection source
  let pending := scopedLaterRound base capacity scalarWidth empty params within odd nontrivial
    services reflection source
  first.seq (Circuit.forRange later (fun _ => pending))

private lemma same_store_read_support {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum} {shape : CShape} {R : Register} {H : Type} [Fintype H]
    {environment : (StoredWordInput.model services).Environment}
    {actual prior : Circuit (StoredWordInput.model services) pre post}
    (same : Circuit.SameOutcomes environment (left := actual) (right := prior) (fun _ => ())
      (fun _ => ())) (state : State pre R (services.HiddenState × H))
    (read : CInputRef post shape) (valid : shape.Value → Prop)
    (support : ReadSupport (prior.execute environment R state) read valid) :
    ReadSupport (actual.execute environment R state) read valid :=
  Circuit.SameOutcomes.storeSupport environment same state
    (fun store => valid (store.read read)) support

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
