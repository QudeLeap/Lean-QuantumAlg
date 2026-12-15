/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Window

/-! # Exact native occurrence count of the original parallel swap -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
noncomputable section
open EncodedBit
lemma windowProgram_card (capacity : Nat) :
    (windowProgram capacity).eventCost.card = 3 * capacity := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, windowProgram,
    Word.ParallelSwap.Frame.program_eventTrace]
  simp [ResourcePool.ofList]
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
