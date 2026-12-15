/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Resources.Reflection.Fast.P256

/-! # Count the stored native nodes of the actual selected P-256 reflection -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256

open Arithmetic.Point.Window.Reflection.Sparse
open Arithmetic.P256.Point.Window.Sampling (reflection_time)

noncomputable section

lemma selected_reflection_word_size :
    SparseInstance.reflectionProgram.size = 7659 := by
  rw [SparseInstance.reflectionProgram, fastProgram_size, reflection_time]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256
