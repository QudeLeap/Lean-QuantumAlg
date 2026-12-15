/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

/-! # Source width of the original chronological short-DLP readout -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

/-- The original two exponent registers determine the ordered result width. -/
public abbrev resultBits (m ell _width : Nat) : Nat := ell + m + ell

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
