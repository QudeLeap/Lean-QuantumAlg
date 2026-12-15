/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Store
import QuantumAlg.Core.Execution.Store.Read

/-! # The actual inverse readout writes preserve the complete borrowed input tuple -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma measured_window_keeps_input {ctx : RuntimeCtx .quantum}
    {total : Nat} (count : Nat) (ports : Ports ctx total count)
    (original : Store ctx) (outcome : Bits count) {shape : CShape}
    (input : CInputRef ctx shape)
    (separated : ∀ bit, (ports.output bit).key ∉ input.storageKeys) :
    (outcomeStore count ports original outcome).read input = original.read input := by
  induction count generalizing original with
  | zero => rfl
  | succ count inductionHypothesis =>
      rcases outcome with ⟨head, tail⟩
      let written := original.write (ports.measuredOutput 0) (.finite (headOutcome ports head))
      have restSeparated (index : Fin count) :
          (ports.tail.output index).key ∉ input.storageKeys := by
        rw [Ports.tail_output]
        exact separated index.succ
      have firstSeparated : (ports.measuredOutput 0).key ∉ input.storageKeys := by
        rw [ports.measuredOutput_key]
        exact separated 0
      exact (inductionHypothesis ports.tail written tail restSeparated).trans
        (Store.read_write_of_not_mem_storageKeys original (ports.measuredOutput 0)
          (.finite (headOutcome ports head)) input firstSeparated)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
