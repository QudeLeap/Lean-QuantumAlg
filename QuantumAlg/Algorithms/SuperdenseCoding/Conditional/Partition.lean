/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Resources
import all QuantumAlg.Core.Execution.Circuit.LayoutView
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Fixed parallel controls on the supplied Bell wires -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution QuantumAlg.Gate.ClassicalMask

private abbrev controlledModel : ExecutionModel :=
  .quantum AlgorithmGate.model .empty BitWord.model .empty

variable {original viewed : RuntimeCtx .quantum}
  (view : QuantumLayoutView original viewed)
  (leaves : List Leaf) (frame : RuntimeCtx .quantum)
  (covers : (partitionEntries leaves frame).Perm viewed.entries)
  (operator : UnitaryOperator (Qubits 1))

/-- The original roles survive regrouping around disjoint fixed native arms. -/
private def nativePartition :
    Circuit controlledModel original original false :=
  .quantumLayoutView view (.embed (ContextEmbedding.alongPermutation covers)
    ((treeFromPartition leaves frame covers).nativeCode operator .empty BitWord.model .empty))

private lemma nativePartition_time
    (path : (nativePartition view leaves frame covers operator).Path) :
    (nativePartition view leaves frame covers operator).quantumTime path ≤ 1 :=
  (treeFromPartition leaves frame covers).native_quantumTime_le operator .empty BitWord.model
    .empty path

private lemma nativePartition_size :
    (nativePartition view leaves frame covers operator).size =
      1 + (1 + ((treeFromPartition leaves frame covers).nativeCode
        operator .empty BitWord.model .empty).size) :=
  rfl

end

end QuantumAlg.SuperdenseCoding.Execution
