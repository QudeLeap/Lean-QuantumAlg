/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.PhaseKickback.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.PhaseKickback.Endpoint.Execution
import all QuantumAlg.Primitives.PhaseKickback.Construction
import all QuantumAlg.Components.Oracle.Xor.Model
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Circuit.Size

/-! # Stored size of the complete phase kickback execution -/

namespace QuantumAlg.PhaseKickback

/-- Count the actual source word, its physical placement and the execution wrapper. -/
public lemma algorithm_codeSize (n : Nat) :
    (algorithm n).run.code.size = 3 := by
  change (code n).size = 3
  rfl

end QuantumAlg.PhaseKickback
