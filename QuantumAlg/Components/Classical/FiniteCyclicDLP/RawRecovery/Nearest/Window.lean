/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Model
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Normalized
import QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Util.Classical.Modular.Basic
import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Util.EllipticCurve.FullRange.Nearest
import all QuantumAlg.Util.EllipticCurve.FullRange.StrictWindow
import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput
import all QuantumAlg.Util.Real.DyadicPhaseDistance
import Mathlib.Algebra.Field.ZMod

/-! # Checked nearest recovery at the declared Fourier width -/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open ClassicalAlgorithms.Modular FiniteCyclicDLP
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open FiniteCyclicDLP.Canonical.Probability.RecoveryBridge
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery

variable {G : Type*} [Group G] {width : Nat}

private lemma nearest_normalize_residue {order : Nat} [NeZero order]
    (spec : ModulusSpec width) (sameOrder : spec.modulus = order)
    (frequency : ZMod order) (raw : Fin (2 ^ width))
    (window : qpePhaseDistance width ((frequency.val : ℝ) / order) raw <
      1 / (2 * order)) :
    (Residue.ofNat spec (NearestResidue.quotient (raw.val * spec.modulus) (2 ^ width))).val =
      frequency.val := by
  have positive : 0 < order := Nat.pos_of_ne_zero (NeZero.ne order)
  change NearestResidue.quotient (raw.val * spec.modulus) (2 ^ width) % spec.modulus = _
  rw [sameOrder]
  exact nearest_mod_eq_of_phase_window width order frequency.val
    (modulusSpec_width_pos spec) positive (ZMod.val_lt _) raw window

/-- Both strict windows feed the actual nearest decoder's two success flags and candidate. -/
lemma nearest_outputCells_of_recoverableWindow (problem : KnownOrderProblem G)
    (prime : problem.order.Prime) (input : SecretInput problem) (spec : ModulusSpec width)
    (sameOrder : spec.modulus = problem.order) (raw : Branch width)
    (accepted : recoverableWindow width input.secret raw) :
    Nearest.outputCells spec raw.1.val raw.2.val =
      .product (.bit true)
        (.product (CShape.wordOfNat width input.secret.val) (.bit true)) := by
  let : Fact problem.order.Prime := ⟨prime⟩
  let : NeZero problem.order := ⟨problem.order_ne_zero⟩
  obtain ⟨frequency, nonzero, leftWindow, rightWindow⟩ := accepted
  let unit := Units.mk0 frequency nonzero
  let normalized := Nearest.normalize spec raw.1.val raw.2.val
  have left : normalized.left.val = (unit : ZMod problem.order).val :=
    nearest_normalize_residue spec sameOrder frequency raw.1 leftWindow
  have right : normalized.right.val = (-input.secret * (unit : ZMod problem.order)).val :=
    nearest_normalize_residue spec sameOrder (-input.secret * frequency) raw.2 rightWindow
  have coprime : Nat.Coprime normalized.left.val spec.modulus := by
    rw [left, sameOrder]
    exact ZMod.val_coe_unit_coprime unit
  let inverse := ClassicalAlgorithms.NumberTheory.inverseCandidate spec normalized.left
  let output := ClassicalRoutines.FiniteCyclicDLP.outputOf spec
    (helperInput spec normalized inverse)
  have success : Nearest.outputOfNormalized spec normalized = some output := by
    simp only [Nearest.outputOfNormalized, output, inverse,
      ClassicalAlgorithms.NumberTheory.TryInv.tryInv_eval_some_value spec _ coprime]
  have candidate : output.candidate.val = input.secret.val :=
    helperOutput_normalized_candidate_val problem input unit spec sameOrder normalized left right
  have verified : output.verified = true :=
    helperOutput_normalized_verified problem input unit spec sameOrder normalized left right
  change Nearest.outputCellsNormalized spec normalized = _
  rw [Nearest.outputCellsNormalized_of_some _ _ _ success, candidate, verified]

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
