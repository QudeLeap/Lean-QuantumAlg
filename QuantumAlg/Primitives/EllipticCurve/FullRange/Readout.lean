/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Primitives.QFT.Mathematics
import all QuantumAlg.Util.FinPow

/-! # Paired inverse Fourier coefficients on complete exponent registers -/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

/-- The two inverse Fourier rows on the complete packed physical source. -/
def readoutCoefficient (width : Nat) (raw source : Branch width) : ℂ :=
  ((star (QFTOperator width)).tensor (star (QFTOperator width)))
    (prodEquiv raw) (prodEquiv source)

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
