/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-! # Static charge for both native arms of each fixed numerator selector -/

namespace QuantumAlg.MeasuredUncompute.NumeratorReset.Native

open Execution Gate.ClassicalMask

noncomputable section

/-- The actual program stores two fixed arms for each wire and keeps the original frame. -/
lemma code_size (width : Nat) (allowAllocation : Bool) :
    (code width allowAllocation).size = if width = 0 then 1 else 6 * width + 3 := by
  cases width with
  | zero => rfl
  | succ width =>
      let active := width + 1
      let leaves := roleLeaves (wires active) (qubits active) (outcomes active)
      let frame := roleFrame (wires active) (qubits active) (outcomes active)
      have leavesCount : leaves.length = active := List.length_ofFn
      have treeSize :
          ((roleTree (wires active) (qubits active) (outcomes active) (distinct active)).code
            .empty .empty .empty).size = 6 * active + 1 := by
        exact (maskPartition_tree_code_size leaves frame
          (rolePartition_covers (wires active) (qubits active) (outcomes active)
            (distinct active)) .empty .empty .empty).trans
          (congrArg (fun count => 6 * count + 1) leavesCount)
      rw [ite_eq_right (Nat.succ_ne_zero width)]
      change 1 + (1 + ((roleTree (wires active) (qubits active) (outcomes active)
        (distinct active)).code .empty .empty .empty).size) = 6 * active + 3
      rw [treeSize]
      omega

end

end QuantumAlg.MeasuredUncompute.NumeratorReset.Native
