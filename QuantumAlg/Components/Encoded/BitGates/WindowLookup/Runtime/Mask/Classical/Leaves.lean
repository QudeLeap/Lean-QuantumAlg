/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Count
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Core.Base.Accounting.Weighted

/-! # Lower bounds from each paid parity operation and actual selector leaf -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}

/-- Each column pays one clear and twice the complete result width in native operations. -/
lemma rowProgram_classical_weight_eq (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns))
    (path : (rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((rowProgram (oracles := oracles) (services := services)
        measured parity temporary table indices).resourcePool path) =
        indices.length * (2 * wordWidth + 1) := by
  induction indices with
  | nil =>
      dsimp only [rowProgram, Circuit.Path] at path
      cases path
      simp [rowProgram, Circuit.resourcePool, Circuit.eventTrace]
  | cons index rest ih =>
      dsimp only [rowProgram, Circuit.Path] at path
      have tail := ih path.2
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (((RuntimeParity.program (oracles := oracles) (services := services)
          (parity index) temporary (RuntimeParity.inputs (table index) measured)).seq
          (rowProgram (oracles := oracles) (services := services)
            measured parity temporary table rest)).resourcePool path) = _
      rw [classicalWeight_seq, RuntimeParity.program_classical_weight]
      simp only [RuntimeParity.inputs, List.length_ofFn, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

/-- Each actually executed leaf contributes its minimum native charge. -/
lemma circuitAt_leaf_weight_le (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (weight : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat)
    (floor : Nat) (callbackFloor : ∀ label path,
      floor ≤ ResourcePool.weightedCount weight ((callback label).resourcePool path))
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width)
    (path : (frame.circuitAt physical sameWires callback tree depth fits offset bounded).Path) :
    tree.leaves * floor ≤ ResourcePool.weightedCount weight
      ((frame.circuitAt physical sameWires callback tree depth fits offset bounded).resourcePool
        path) := by
  induction tree generalizing depth offset with
  | skip remaining => simp [SelectorTrie.leaves]
  | leaf => simpa only [circuitAt, SelectorTrie.leaves, Nat.one_mul] using callbackFloor _ path
  | @fork remaining left right leftIH rightIH =>
      dsimp only [circuitAt, placedCircuit, Circuit.Path] at path
      have leftBound := leftIH (depth + 1) (by omega) offset (left_bound bounded) path.2.1
      have rightBound := rightIH (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded) path.2.2.2.1
      change _ ≤ ResourcePool.weightedCount weight
        (ResourcePool.ofList (_ ++ (_ ++ (_ ++ (_ ++ _)))))
      simp only [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
      dsimp only [SelectorTrie.leaves]
      simp only [Circuit.resourcePool] at leftBound rightBound
      rw [Nat.add_mul]
      omega

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
