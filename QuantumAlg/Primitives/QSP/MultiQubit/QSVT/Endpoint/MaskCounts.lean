/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.Toffoli.Refinement.Resources
import all QuantumAlg.Components.Oracle.Projector.Zero.SourceWork.Resources
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Resources

/-! # Native gate coordinates of the original zero-projector source mask -/

namespace QuantumAlg.QSP.MultiQubit.QSVT

noncomputable section

open Gate.Toffoli EncodedBit.Word.OneDirtyLayout

private def maskToffolis (width : Nat) : Nat :=
  if width = 2 then 1 else if width = 3 then 4 else if width = 4 then 10
  else if 5 ≤ width then 8 * (width - 3) else 0

private lemma maskToffolis_eq (width : Nat) (nonzero : width ≠ 0) (notOne : width ≠ 1) :
    gateCount width = maskToffolis width := by
  match width with
  | 0 => exact (nonzero rfl).elim
  | 1 => exact (notOne rfl).elim
  | 2 | 3 | 4 => decide
  | extra + 5 =>
      have bound : 5 ≤ extra + 5 := by omega
      rw [gateCount_of_five_le bound]
      simp [maskToffolis, bound]

private def maskNativeLiterals (oracles : OracleModel) (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model oracles) :=
  let one : Resource.Event (.quantum AlgorithmGate.model oracles) → _ :=
    fun event => ResourcePool.singleton (model := .quantum AlgorithmGate.model oracles) event
  (2 * width) • one (.gate .singleQubit) +
    (if width = 0 then one (.gate .singleQubit)
    else if width = 1 then one (.gate .cnot)
    else maskToffolis width • (9 • one (.gate .singleQubit) + 6 • one (.gate .cnot)))

/-- The original zero/one-control cases and every expanded Toffoli retain their
exact coordinates. -/
lemma expandedMaskBudget_eq (oracles : OracleModel) (width : Nat) :
    Gate.Toffoli.expandedBudget oracles (ZeroProjector.SourceWork.budget oracles width) =
      maskNativeLiterals oracles width := by
  unfold ZeroProjector.SourceWork.budget maskNativeLiterals
  rw [map_add, map_nsmul, expandedBudget_singleton]
  by_cases zero : width = 0
  · simp only [zero, ↓reduceIte, expandedBudget_singleton, replaceEvent]
  · by_cases one : width = 1
    · simp only [one, Nat.one_ne_zero, ↓reduceIte, expandedBudget_singleton, replaceEvent]
    · simp only [zero, one, ↓reduceIte, map_nsmul, expandedBudget_singleton, replaceEvent,
        maskToffolis_eq width zero one]

end

end QuantumAlg.QSP.MultiQubit.QSVT
