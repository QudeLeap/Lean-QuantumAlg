/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selector.Space

/-! # Fixed space allowances for positive and empty EH executions -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite

open Execution

noncomputable section

variable {N : Nat}

/-- The independent zero allowance is one optional word; positive counts share fixed storage. -/
def additionalSpace (N : Nat) : Nat → SpacePool .quantum
  | 0 => SpacePool.ofShape (.option (.unsignedWord (modulusBits N)))
  | _ + 1 => Retry.additionalSpace N


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
