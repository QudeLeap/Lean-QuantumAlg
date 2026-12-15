/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Init
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Periodic distance on a dyadic phase grid -/

namespace QuantumAlg

noncomputable section

/-- Periodic distance between a phase and a dyadic estimate. -/
def qpePhaseDistance (t : Nat) (φ : Real) (j : Fin (2 ^ t)) : Real :=
  ‖((φ - (j.val : Real) / (2 : Real) ^ t : Real) : UnitAddCircle)‖

/-- Principal representative of the phase-grid error in `[-1/2, 1/2]`. -/
def qpePrincipalError (t : Nat) (φ : Real) (j : Fin (2 ^ t)) : Real :=
  let δ := φ - (j.val : Real) / (2 : Real) ^ t
  δ - round δ

lemma qpePrincipalError_abs_le (t : Nat) (φ : Real)
    (j : Fin (2 ^ t)) :
    |qpePrincipalError t φ j| <= 1 / 2 := by
  simpa [qpePrincipalError] using
    abs_sub_round (φ - (j.val : Real) / (2 : Real) ^ t)

/-- Periodic phase distance is the absolute value of the principal error. -/
lemma qpePhaseDistance_eq_abs_principalError (t : Nat) (φ : Real)
    (j : Fin (2 ^ t)) :
    qpePhaseDistance t φ j = |qpePrincipalError t φ j| := by
  rw [qpePhaseDistance, UnitAddCircle.norm_eq]
  rfl

end

end QuantumAlg
