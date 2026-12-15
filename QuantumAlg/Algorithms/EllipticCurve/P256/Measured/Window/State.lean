/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Problem
public import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Context
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Context
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Zero

/-! # Physical output-state promise of the complete paid P-256 window run -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

/-- Every observed optional result leaves the complete retained owned bank in physical zero. -/
def zeroRequirement : StateRequirement Pre Post := endpointZeroRequirement

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
