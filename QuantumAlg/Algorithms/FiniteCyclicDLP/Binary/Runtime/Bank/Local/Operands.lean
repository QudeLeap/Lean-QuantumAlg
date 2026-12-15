/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.PrefixLayout

/-! # The actual placed preparation inherits every allocated operand invariant -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

variable {caller : RuntimeCtx .quantum} {width : Nat}
    (bank : OwnedBank caller) (cells : Cells caller (bankWorkShapes width))
    (distinct : cells.Distinct) (fits : width + 1 ≤ bank.count)
    (qubits : ∀ wire : Fin bank.count, (bank.layout.wire wire).dimension = 2)

lemma bankInLocalContext_inputLayout :
    (bankInLocalContext bank cells distinct fits qubits).InputLayout := by
  unfold bankInLocalContext
  apply bankFromCells_inputLayout

lemma bankInLocalContext_prefixLayout :
    (bankInLocalContext bank cells distinct fits qubits).PrefixLayout := by
  unfold bankInLocalContext
  apply bankFromCells_prefixLayout

/-- Copying the borrowed order targets actual local storage, with the same external key. -/
lemma bankInLocalContext_order_key :
    (bankInLocalContext bank cells distinct fits qubits).order.key ∈ cells.keys := by
  unfold bankInLocalContext
  let present : cellEntries cells ⊆ (bankLocalContext bank cells distinct).entries :=
    fun _ member => List.mem_append_left _ member
  rw [← relocateCells_keys cells present]
  apply bankFromCells_order_key

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
