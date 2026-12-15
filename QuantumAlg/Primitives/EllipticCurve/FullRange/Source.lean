/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.FullRange.Support
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Register
import all QuantumAlg.Core.Base.Tensor.Certified

/-! # Normalized exponent pair and arbitrary retained reference -/

namespace QuantumAlg.EllipticCurve.FullRange.Geometry

noncomputable section

/-- The normalized state on every physical pair of exponent labels. -/
def bareState (width : Nat) : NormalizedVector (branchRegister width) :=
  NormalizedVector.prodTensor (exponentState width) (exponentState width)

/-- Full-range source with an arbitrary normalized coherent Reference factor. -/
def sourceState (width : Nat) {Reference : Register} (reference : NormalizedVector Reference) :
    NormalizedVector ((branchRegister width).prod Reference) :=
  NormalizedVector.prodTensor (bareState width) reference

end

end QuantumAlg.EllipticCurve.FullRange.Geometry
