/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.ExceptionalOffsetAveraging

/-! # Full-range branch indices and admissibility -/

namespace QuantumAlg.EllipticCurve.FullRange

noncomputable section

/-- Two complete exponent registers, with no subgroup-order cutoff. -/
abbrev Branch (width : Nat) := Fin (2 ^ width) × Fin (2 ^ width)

variable {G : Type*} [Group G]

/-- Full-range branches on which every selected group addition is admissible. -/
def admissibleBranches (width steps : Nat)
    (selected : Branch width → Fin steps → Bool)
    (addend : Branch width → Fin steps → G) (seed : G) : Finset (Branch width) := by
  classical
  exact Finset.univ.filter fun branch =>
    ExceptionalOffsetAveraging.Admissible steps selected (addend branch) seed branch

end

end QuantumAlg.EllipticCurve.FullRange
