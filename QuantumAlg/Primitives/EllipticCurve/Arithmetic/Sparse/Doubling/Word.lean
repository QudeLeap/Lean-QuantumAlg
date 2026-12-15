/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Canonical result word of parameterized modular doubling -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

def doubledWord (params : Parameters) (target : Word params) : Word params :=
  ⟨(2 * target.val) % modulus params,
    lt_trans (Nat.mod_lt _ (modulus_positive params)) (modulus_lt_capacity params)⟩

lemma doubledWord_canonical (params : Parameters) (target : Word params) :
    Canonical params (doubledWord params target) := Nat.mod_lt _ (modulus_positive params)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
