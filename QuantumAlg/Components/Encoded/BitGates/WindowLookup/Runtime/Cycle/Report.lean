/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Bounds

/-!
# Numerical runtime-table cycle bounds at 256 bits

Full windows, tail windows and the three-round schedule instantiate the
separate CNOT and paid native-classical bounds of the runtime-table cycle.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

/-- Full sixteen-bit runtime cycle bounds retain their two original distinct coordinates. -/
lemma runtimeCycle_full16_limits :
    staticCycleCnotLimit 256 7 8 = 33686010 ∧
      runtimeCycleClassicalLimit 256 7 8 = 33619969 := by
  norm_num [staticCycleCnotLimit, runtimeCycleClassicalLimit]

/-- The actual four-bit tail has the same paid per-bit classical interpretation. -/
lemma runtimeCycle_tail4_limits :
    staticCycleCnotLimit 256 1 2 = 8226 ∧
      runtimeCycleClassicalLimit 256 1 2 = 8209 := by
  norm_num [staticCycleCnotLimit, runtimeCycleClassicalLimit]

/-- Three rounds of six calls across both streams have separate original coordinate ceilings. -/
lemma runtimeCycle_threeRound_limits :
    18 * (2 * (16 * staticCycleCnotLimit 256 7 8 +
      staticCycleCnotLimit 256 1 2)) = 19403437896 ∧
    18 * (2 * (16 * runtimeCycleClassicalLimit 256 7 8 +
      runtimeCycleClassicalLimit 256 1 2)) = 19365397668 := by
  norm_num [staticCycleCnotLimit, runtimeCycleClassicalLimit]

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
