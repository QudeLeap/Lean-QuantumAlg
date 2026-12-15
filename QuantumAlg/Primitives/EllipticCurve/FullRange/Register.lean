/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Register

/-! # The complete pair of exponent registers -/

namespace QuantumAlg.EllipticCurve.FullRange.Geometry

/-- The complete pair of physical exponent registers as mathematical source coordinates. -/
abbrev branchRegister (width : Nat) : Register := (Qubits width).prod (Qubits width)

end QuantumAlg.EllipticCurve.FullRange.Geometry
