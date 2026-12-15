/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Bounds

/-!
# Numerical static-table cycle bounds at 256 bits

The full sixteen-bit window and four-bit tail instantiate the separate
CNOT and native-classical bounds for the same static-table primitive.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

/-- The full sixteen-bit static primitive reports its two actual coordinates separately. -/
lemma staticCycle_full16_limits :
    staticCycleCnotLimit 256 7 8 = 33686010 ∧
      staticCycleClassicalLimit 256 7 8 = 16842753 := by
  norm_num [staticCycleCnotLimit, staticCycleClassicalLimit]

/-- The four-bit tail primitive has the same separate-coordinate interpretation. -/
lemma staticCycle_tail4_limits :
    staticCycleCnotLimit 256 1 2 = 8226 ∧
      staticCycleClassicalLimit 256 1 2 = 4113 := by
  norm_num [staticCycleCnotLimit, staticCycleClassicalLimit]

end QuantumAlg.EncodedBit.WindowLookup
