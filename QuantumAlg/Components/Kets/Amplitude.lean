/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Kets

/-! # Actual DATA of the sparse complete returned-matrix family. -/

namespace QuantumAlg.NormalizedVector
noncomputable section

def rootThreeFactorsAmplitude (width : Nat) : ℂ :=
  ((invSqrt2 ^ width * invSqrt2 ^ width) * invSqrt2 ^ width)

end
end QuantumAlg.NormalizedVector
