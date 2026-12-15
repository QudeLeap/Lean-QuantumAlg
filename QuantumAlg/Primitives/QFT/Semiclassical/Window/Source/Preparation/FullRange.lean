/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Kets
import all QuantumAlg.Core.Base.State.RangeUniform
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Primitives.QFT.Mathematics
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation

/-! # The complete mathematical exponent source with an arbitrary Reference -/

namespace QuantumAlg.QuantumFourierTransform.Semiclassical.Window.Source

open QuantumAlg.FiniteCyclicDLP
open NormalizedVector

noncomputable section

private lemma fullRange_coefficient (width : Nat) :
    invSqrt2 ^ width = invSqrtOrder (2 ^ width) := by
  have factor : invSqrt2 ^ width = invSqrtN width := by
    induction width with
    | zero => simp only [pow_zero, invSqrtN, Real.sqrt_one, Complex.ofReal_one, inv_one]
    | succ width ih => rw [pow_succ', ih, invSqrtN_succ]
  exact factor.trans (by
    simp only [invSqrtOrder, invSqrtN, Nat.cast_pow, Nat.cast_ofNat])

private def fullRangeExponentState (width : Nat) : NormalizedVector (Qubits width) :=
  rangeUniformState (2 ^ width) width (Nat.two_pow_pos width) (le_refl _)

private lemma fullRangeExponentState_apply (width : Nat) (row : Fin (2 ^ width)) :
    fullRangeExponentState width row = invSqrtOrder (2 ^ width) := by
  simp only [fullRangeExponentState, rangeUniformState_apply, ite_eq_left row.isLt]

/-- The exact uniform state on the original pair of complete exponent registers. -/
def fullRangePairedState (width : Nat) :
    NormalizedVector ((Qubits width).prod (Qubits width)) :=
  NormalizedVector.prodTensor (fullRangeExponentState width) (fullRangeExponentState width)

/-- Keep the external Reference factor on the complete mathematical paired source. -/
def fullRangeSourceState (width : Nat) {Reference : Register}
    (reference : NormalizedVector Reference) :
    NormalizedVector (((Qubits width).prod (Qubits width)).prod Reference) :=
  NormalizedVector.prodTensor (fullRangePairedState width) reference

/-- Both mathematical zero columns yield the exact complete exponent source. -/
lemma window_source_pairedFullRange_zero_column (width : Nat)
    (row : ((Qubits width).prod (Qubits width)).Index) :
    UnitaryOperator.prodTensor (uniformPreparation width) (uniformPreparation width) row (0, 0) =
      fullRangePairedState width row := by
  simp only [UnitaryOperator.prodTensor_apply, fullRangePairedState,
    NormalizedVector.prodTensor_apply, window_source_uniformPreparation_zero_column,
    fullRangeExponentState_apply, fullRange_coefficient]

end

end QuantumAlg.QuantumFourierTransform.Semiclassical.Window.Source
