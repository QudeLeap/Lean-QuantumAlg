/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Util.Real.DyadicPhaseDistance
import Mathlib.Data.ZMod.Basic

/-! # Strict Fourier windows and the full-range recovery event -/

namespace QuantumAlg.EllipticCurve.FullRange

noncomputable section

variable {order : Nat} [NeZero order]

/-- The strict two-phase event of one cyclic character, with the negative
right frequency required by recovery. -/
def characterWindow (width : Nat) (secret frequency : ZMod order) (raw : Branch width) : Prop :=
  qpePhaseDistance width ((frequency.val : ℝ) / order) raw.1 < 1 / (2 * order) ∧
    qpePhaseDistance width (((-secret * frequency).val : ℝ) / order) raw.2 < 1 / (2 * order)

/-- The observable union of all nonzero-character strict windows. -/
def recoverableWindow (width : Nat) (secret : ZMod order) (raw : Branch width) : Prop :=
  ∃ frequency : ZMod order, frequency ≠ 0 ∧ characterWindow width secret frequency raw

namespace FreeWidth

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- The full physical pair is accepted precisely in a nonzero-character strict window. -/
def recoverableEvent (width : Nat) (secret : ZMod order) (raw : Branch width) : Bool :=
  decide (recoverableWindow width secret raw)

omit [NeZero order] in
lemma recoverableEvent_iff (width : Nat) (secret : ZMod order) (raw : Branch width) :
    recoverableEvent width secret raw = true ↔ recoverableWindow width secret raw := by
  simp only [recoverableEvent, decide_eq_true_eq]

end FreeWidth

end

end QuantumAlg.EllipticCurve.FullRange
