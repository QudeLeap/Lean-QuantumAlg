/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap

/-! # Complete-capacity swap resources retain the original three-layer depth -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap

noncomputable section

lemma program_eventTrace (capacity : Nat) :
    (program capacity).eventTrace = List.replicate (3 * capacity) (.gate .cnot) :=
  (frame capacity).program_eventTrace (QubitLayout.canonical _) .empty

lemma program_cnot_count (capacity : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program capacity).eventCost = 3 * capacity :=
  (frame capacity).program_cnot_count (QubitLayout.canonical _) .empty

/-- Parallel layers retain their actual width-zero case instead of creating dummy events. -/
lemma program_quantumTime (capacity : Nat) :
    (program capacity).evaluatedEventDepth Resource.Event.quantumDuration =
      if capacity = 0 then 0 else 3 :=
  (frame capacity).program_quantumTime (QubitLayout.canonical _) .empty

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
