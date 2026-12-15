/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Preparations
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Preparation
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Execution.Trace.Preparation.Count

/-! # The native preparation coordinate of the actual scoped retry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section

private def preparationCoordinateWithin {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum} {allowAllocation : Bool}
    (code : Circuit (StoredWordInput.model services) before after allowAllocation)
    (dimension : ℕ+) (limit : Nat) : Prop :=
  ∀ path : code.Path,
    ResourcePool.count (model := StoredWordInput.model services) (.preparation dimension)
      (code.resourcePool path) ≤ limit

/-- The actual dimension-two preparation coordinate is within the independent 854 allowance. -/
private lemma p256ScopedRetryRun_qubitPreparations_le (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape 256 256)) (laterCount : Nat) :
    preparationCoordinateWithin
      (p256ScopedRetryRun base empty services input (laterCount + 1)).code (2 : ℕ+) 854 :=
  QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped.preparation_coordinate
    (p256ScopedRetryRun base empty services input (laterCount + 1)).code 2 854
    (p256ScopedRetryRun_preparations base empty services input laterCount)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
