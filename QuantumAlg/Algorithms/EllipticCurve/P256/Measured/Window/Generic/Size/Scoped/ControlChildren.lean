/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Children

/-! # Stored sizes of the actual selected chain enable and normal children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit

noncomputable section

private lemma p256_normal_program_size :
    (Chain.Normal.program 256).size = 5091 ∧ (Chain.Normal.inverseProgram 256).size = 5091 :=
  normal_program_size 256

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
