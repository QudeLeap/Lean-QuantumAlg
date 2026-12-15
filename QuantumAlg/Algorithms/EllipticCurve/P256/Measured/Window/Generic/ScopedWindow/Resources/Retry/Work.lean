/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Schedule.Classical
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Work
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Events
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # The measured continuation and all-path work of the three-attempt P-256 driver -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Circuit.PathMetric
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape 256 256))

private abbrev initialDecision :=
  SmallOrder.Preparation.code (model := StoredWordInput.model services)
    (SmallOrder.Preparation.windowBaseCount 256) input

private lemma checking_card : (checkingPool services 256 256).card ≤ 4080040 :=
  CandidateCheck.Native.Nearest.storedCheckerEnvelope_card_le
    (StoredWordInput.model services) 256 256

/-- Each possible pending branch can pay a fresh reload, the entire schedule and verification. -/
lemma p256ScopedRetryRun_work_after_decision
    (path : (p256ScopedRetryRun base empty services input 3).code.Path) :
    classicalWork.charge (p256ScopedRetryRun base empty services input 3).code path ≤
      classicalWork.charge (initialDecision base services input) path.1.1.1.1.1 +
        11199053221 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.after_decision
    base 256 256 empty SparseInstance.parameters p256_width p256_odd p256_nontrivial services
    p256ScopedReflection input 2 (first_window_bounds base empty services)
    (later_window_bounds base empty services) (checking_card services) path

/-- The full envelope includes every syntactically possible small-order scan. -/
lemma p256ScopedRetryRun_three_classical_operations :
    WorkWithin (p256ScopedRetryRun base empty services input 3).code 19553159270 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.work_all_paths
    base 256 256 empty SparseInstance.parameters p256_width p256_odd p256_nontrivial services
    p256ScopedReflection input 2 (suffix := 11199053221) (limit := 8354106049)
    (p256ScopedRetryRun_work_after_decision base empty services input)
    (SmallOrder.Preparation.envelope_card_le (StoredWordInput.model services) 256 256 16)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
