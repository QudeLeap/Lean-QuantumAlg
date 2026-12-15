/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # Literal coordinate counts for the original fresh-bank sampler -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

/-- The CNOT occurrences across all retained samples at the given exponent width. -/
macro "orderedDLPCnotEvents% " width:term:max repeats:term:max : term =>
  `($repeats * (6 * $width + 4 * ($width).choose 2 + 6 * ($width / 2)))

/-- The single-qubit gate occurrences across the fitted Fourier samples. -/
macro "orderedDLPSingleEvents% " width:term:max repeats:term:max : term =>
  `($repeats * (24 * $width + 6 * ($width).choose 2))

/-- Expand the native event counts of the original fresh-bank sampling program. -/
macro "orderedDLPSamplingCounts% " width:term:max repeats:term:max
    groupDimension:term:max : term =>
  `(let sampleBits : Nat := $repeats * ($width + $width)
    ResourcePool.ofCounts
      [(.oracle .ux, $repeats),
        (.gate .cnot, orderedDLPCnotEvents% $width $repeats),
        (.gate .singleQubit, orderedDLPSingleEvents% $width $repeats),
        (.preparation (2 : ℕ+), sampleBits),
        (.preparation $groupDimension, $repeats),
        (.measurement (2 : ℕ+), sampleBits)])

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
