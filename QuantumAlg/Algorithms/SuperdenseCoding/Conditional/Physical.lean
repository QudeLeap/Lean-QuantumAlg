/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Partition

/-! # Physical products of selected original-wire Pauli gates -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate

variable {ctx : RuntimeCtx .quantum} {count : Nat}
  (wires : Fin count ↪ Fin ctx.systemCount)
  (qubits : ∀ index, (ctx.quantumLayout.wire (wires index)).dimension = 2)
  (gate : UnitaryOperator (Qubits 1))
  (environment : controlledModel.Environment)

private def selectedPhysicalProduct (read : Fin count → Bool) :
    UnitaryOperator ctx.register :=
  (List.ofFn fun index => if read index then
    (Gate.singleQubitAt ctx.quantumLayout controlledModel.quantumOracles gate (wires index)
      (qubits index)).matrix environment.quantum
    else 1).foldr (fun operator earlier => earlier * operator) 1

end

end QuantumAlg.SuperdenseCoding.Execution
