/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.MeasurementCount
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Work.QueryFloor
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Tally

/-! # Measurements on each actual three-round P-256 scoped path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

private def RetryMeasurementBound {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) before after) (limit : Nat) : Prop :=
  ∀ path : code.Path, measurements code path ≤ limit

private def RetryMeasurementCount {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) before after) : Prop :=
  ∀ path : code.Path, ∃ used ≤ 2, measurements code path = (used + 1) * 71526

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

/-- Opening measurements and the final reset together cost one paid attempt. -/
lemma scoped_three_round_measurements :
    RetryMeasurementCount (p256ScopedRetryRun base empty services input 3).code :=
  AttemptCost.count (later := 2) (reads := 71526) (floor := 3435267972)
    (code := (p256ScopedRetryRun base empty services input 3).code)
    (scoped_measured_query_floor base empty services input)

/-- The exact path count implies the original three-round ceiling. -/
private lemma p256ScopedRetryRun_three_measurements_le :
    RetryMeasurementBound (p256ScopedRetryRun base empty services input 3).code 215432 :=
  count_bound (later := 2) (reads := 71526) (floor := 3435267972)
    (code := (p256ScopedRetryRun base empty services input 3).code)
    (scoped_measured_query_floor base empty services input) (by decide)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
