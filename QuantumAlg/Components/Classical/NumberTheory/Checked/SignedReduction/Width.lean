/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Model
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth

/-! # Exact signed width for a capacity modulus -/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction

/-- One input bit accommodates the modulus. The native coefficients use two further bits. -/
lemma signedWidth_eq (width : Nat) : signedWidth width = width + 3 := by
  change ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth (width + 1) = _
  rw [ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq]
  omega

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction
