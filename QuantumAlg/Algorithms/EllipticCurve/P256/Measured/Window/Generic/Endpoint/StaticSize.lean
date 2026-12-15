/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Literal

/-! # The fixed P-256 endpoint charges all stored syntax -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution
open PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

private lemma endpoint_static_size_le : endpointRun.code.size ≤ 11018545400688 :=
  p256_scoped_three_static_size_le endpointPre endpointEmpty .empty endpointInput

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
