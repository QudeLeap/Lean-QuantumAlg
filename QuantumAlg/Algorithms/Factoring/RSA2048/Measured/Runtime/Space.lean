/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Live
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Space.Scratch

/-! # Independent simultaneous classical capacity of the actual four-batch run -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

/-- Native arithmetic and the loader fit below the existing recovery peak.
Only the four shared paid input words add 8,193 retained bits. -/
lemma runtimeSpaceLimit_classicalBits {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.runtimeSpaceLimit N 4 .classicalBits = 1_053_148_166_786 := by
  change RSA.Measured.Runtime.runtimeLiveSpace N 4 .classicalBits +
    RSA.Measured.Runtime.runtimeScratchSpace N .classicalBits = _
  exact congrArg₂ Nat.add (liveSpace_fixed_bits model) (runtimeScratch_classicalBits model)

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
