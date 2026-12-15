/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.Peak

/-! # The original 132 GB peak bound on the same complete four-batch run -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

private abbrev actual (N : Nat) :=
  storedAlgorithm (.empty : RuntimeCtx .quantum) RuntimeCtx.runtimeCtx_empty_quantumWires N 4

/-- Every native path satisfies the original decimal 132 GB limit on both classical roles. -/
lemma classicalPeak_le_132GB {N : Nat} (fixed : NativeRSA2048.FixedWidthModel N)
    (path : (actual N).run.code.Path) :
    (actual N).run.code.peakResidentSpace path .classicalBits ≤ 132 * 8 * 10 ^ 9 ∧
      (actual N).run.code.peakAuxiliarySpace path .classicalBits ≤ 132 * 8 * 10 ^ 9 := by
  let base : RuntimeCtx .quantum := .empty
  let caller := borrowedContext base N
  let empty := borrowedContext_empty base RuntimeCtx.runtimeCtx_empty_quantumWires N
  let modulus := borrowedModulus base N
  have specification : Input N := by
    rw [fixed.modulus_eq]
    exact inputOfKeyPair fixed.pair
  have reaches := run_space caller empty N modulus specification 4 path
  have resident :
      (actual N).run.code.peakResidentSpace path .classicalBits ≤
        (caller.residentSpace + runtimeSpaceLimit N 4) .classicalBits :=
    reaches.1 .classicalBits
  have auxiliary :
      (actual N).run.code.peakAuxiliarySpace path .classicalBits ≤
        (caller.auxiliarySpace + runtimeSpaceLimit N 4) .classicalBits :=
    reaches.2 .classicalBits
  have exactResident := congrArg (fun space : SpacePool .quantum => space .classicalBits)
    (canonical_resident_eq_literal fixed)
  have exactAuxiliary := congrArg (fun space : SpacePool .quantum => space .classicalBits)
    (canonical_auxiliary_eq_literal fixed)
  have residentLimit : 1_053_148_168_835 ≤ 132 * 8 * (10 : Nat) ^ 9 := by norm_num
  have auxiliaryLimit : 1_053_148_166_786 ≤ 132 * 8 * (10 : Nat) ^ 9 := by norm_num
  exact ⟨(resident.trans_eq exactResident).trans residentLimit,
    (auxiliary.trans_eq exactAuxiliary).trans auxiliaryLimit⟩

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
