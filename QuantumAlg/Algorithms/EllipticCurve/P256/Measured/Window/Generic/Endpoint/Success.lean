/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Acceptance
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Success

/-! # The reference-uniform success bounds on the actual P-256 execution -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution PrimeFieldShortWeierstrass
open Arithmetic.Point.Window.Query.Sparse.Source (sparse_scoped_checked)
open Arithmetic.P256.Point.Window.Sampling

noncomputable section

variable (I : DomainParameters.PublicKeyInstance) {R : Register}
  (environment : endpointModel.Environment)
  (supplied : OracleInput .empty endpointPre R)
  (valid : endpointDomain I supplied.caller.localState)

include valid in
/-- One execution, including reset and output packaging, already meets the four-fifths bound. -/
lemma endpoint_oneRound :
    let run := p256ScopedRetryRun endpointPre endpointEmpty .empty endpointInput 1
    ENNReal.ofReal (4 / 5 : ℝ) ≤
      (run.relationalDistribution environment supplied).toOuterMeasure
        {pair | Recovery.AcceptedOutput I pair.2} :=
  endpoint_oneRound_of_law I environment supplied valid sparse_scoped_checked

include valid in
/-- Every reference extension of a valid caller input satisfies the stronger three-round bound. -/
lemma endpoint_threeRounds :
    ENNReal.ofReal (124 / 125 : ℝ) ≤
      (endpointRun.relationalDistribution environment supplied).toOuterMeasure
        {pair | Recovery.AcceptedOutput I pair.2} :=
  endpoint_threeRounds_of_law I environment supplied valid sparse_scoped_checked

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
