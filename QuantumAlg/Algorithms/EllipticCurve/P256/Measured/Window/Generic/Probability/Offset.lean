/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.DomainParameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass

/-! # The standard order meets the offset margins for both P-256 streams -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Factory.Prepared

private lemma p256_offset_bounds {order : Nat} (same : order = DomainParameters.subgroupOrder) :
    WindowOffsetBounds order 256 := by
  subst order
  constructor <;> decide

end QuantumAlg.EllipticCurve.P256.Measured.Window
