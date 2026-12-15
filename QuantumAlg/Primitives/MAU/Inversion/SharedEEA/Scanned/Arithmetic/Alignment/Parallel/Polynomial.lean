/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Alignment.Parallel.Counts
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Independent quadratic bounds for both original-word alignment barrels -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAlignment.Parallel

noncomputable section
open EncodedBit

lemma alignment_card (width : Nat) (field : ArithmeticGeometry.Field) :
    (pairProgram width field).eventCost.card ≤ 6 * ((width + 3) * width) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have actual := pairProgram_counts_direct width field
  have bound := PermutationBarrelParallel.binary_exchangeCount_le
    (controls := width.size) (ArithmeticAlignment.permutation width)
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have polynomial := bound.trans (Nat.mul_le_mul_left (width + 3) size)
  omega

lemma alignment_time (width : Nat) (field : ArithmeticGeometry.Field) :
    (pairProgram width field).evaluatedEventDepth Resource.Event.quantumDuration ≤
      4 * ((width + 3) * width) := by
  rw [pairProgram_quantumTime_direct]
  have bound := PermutationBarrelParallel.binary_exchangeCount_le
    (controls := width.size) (ArithmeticAlignment.permutation width)
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  exact Nat.mul_le_mul_left 4 (bound.trans (Nat.mul_le_mul_left (width + 3) size))

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAlignment.Parallel
