/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret

/-! # Complete execution under equality of the original circuit -/

namespace QuantumAlg.Circuit

open Execution

/-- Transport execution across code equality, including its code-dependent complete path. -/
private lemma execute_heq_of_code_eq {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool} {first second : Circuit model pre post allowAllocation}
    (same : first = second) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (input : State pre Reference (model.HiddenState × History)) :
    HEq (first.execute environment Reference input)
      (second.execute environment Reference input) := by
  cases same
  rfl

end QuantumAlg.Circuit
