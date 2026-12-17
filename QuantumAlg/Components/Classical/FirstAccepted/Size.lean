/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored circuit size of first-accepted selection -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

private lemma firstAccepted_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (inputs : FirstAccepted.Inputs ctx width) (selection : FirstAccepted.Refs ctx width) :
    (FirstAccepted.circuit (model := model) inputs selection).size = 9 := by
  rw [FirstAccepted.circuit, Circuit.circuit_seq_size, FirstAccepted.conditionalCopy,
    Circuit.circuit_ifBit_size]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
