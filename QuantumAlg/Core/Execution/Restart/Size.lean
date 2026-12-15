/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Measurement.Size

/-! # Syntax size of a guarded retry and its retained result cells -/

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

lemma expanded_retry_size {model : ExecutionModel} {pre live post : RuntimeCtx model.kind}
    (first : Circuit model pre live) (reloadAndVerify : Circuit model live live)
    (terminal : Circuit model live post) (latch : CInputRef live .bit) (laterCount : Nat) :
    ((first.seq (Circuit.forRange laterCount
      fun _ => .ifBit latch (.id live) reloadAndVerify)).seq terminal).size =
      3 + first.size + laterCount * (reloadAndVerify.size + 3) + terminal.size := by
  simp only [Circuit.circuit_seq_size, Circuit.forRange_size, Circuit.circuit_ifBit_size,
    Circuit.circuit_id_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

lemma reserved_results_static_size {model : ExecutionModel}
    (ctx : RuntimeCtx model.kind) (dimension : ℕ+) (count : Nat) :
    (MeasurementCells.allocate (model := model) ctx dimension count).size = 1 + 2 * count :=
  (MeasurementCells.allocate_size (model := model) ctx dimension count).trans (Nat.add_comm _ _)

end

end QuantumAlg.Circuit
