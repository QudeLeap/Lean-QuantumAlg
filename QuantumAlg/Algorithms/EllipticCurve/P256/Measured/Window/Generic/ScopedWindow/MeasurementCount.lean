/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow

/-! # Measurements on the same actual scoped P-256 window paths -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalAlgorithms.Modular

noncomputable section

private abbrev measurement (services : ClassicalOracleModel) :
    Resource.Event (StoredWordInput.model services) :=
  .measurement (2 : ℕ+)

private abbrev measurements {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum} {allows : Bool}
    (code : Circuit (StoredWordInput.model services) before after allows) (path : code.Path) :
    Nat := ResourcePool.count (measurement services) (code.resourcePool path)

private def scopedMeasurementModulus : ModulusSpec 256 where
  modulus := modulus
  two_le := Nat.succ_le_of_lt
    (show 1 < modulus by simpa only [SparseInstance.modulus_eq] using p256_nontrivial)
  le_capacity := modulus_lt_capacity.le

private abbrev ScopedWindowIndex := Arithmetic.Point.Window.Sampling.WindowIndex 260

private abbrev scopedActive (index : ScopedWindowIndex) :=
  index.queryHighRemaining 256 + index.queryLowWidth 256 + 1

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
