/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # The P-256 modulus as explicit sparse arithmetic parameters -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance

/-- The standard P-256 word width and sparse complement, with their scalar certificates. -/
def parameters : Arithmetic.Sparse.Parameters where
  width := width
  atLeastTwo := by decide
  complement := complement
  complementPositive := complement_positive
  complementBound := complement_lt_capacity

/-- The generated high suffixes execute in the original P-256 order. -/
lemma terms_eq : Arithmetic.Sparse.terms parameters =
    [(true, 224), (false, 192), (false, 96)] := by decide

/-- The general operand width is exactly the original P-256 width. -/
lemma width_eq : Arithmetic.Sparse.width parameters = width := rfl

/-- The complement is the same exact natural number used by the original arithmetic. -/
lemma complement_eq : Arithmetic.Sparse.complement parameters = complement := rfl

/-- The parameterized modulus is the same field modulus. -/
lemma modulus_eq : Arithmetic.Sparse.modulus parameters = modulus := rfl

/-- Canonicality has the same meaning for every original physical word. -/
lemma canonical_iff (value : Word) : Arithmetic.Sparse.Canonical parameters value ↔
    Canonical value := Iff.rfl

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
