/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Resources
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static syntax of the given pruned native traversal -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

private lemma programAt_size_le (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (callback : Fin (2 ^ width) → UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (leafOverhead : Nat) (overheadPositive : 1 ≤ leafOverhead) (overheadLimit : leafOverhead ≤ 7)
    (leaves : ∀ label, (callback label).size ≤ 4 * (callback label).eventCost.card + leafOverhead)
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) :
    (frame.programAt physical oracles callback tree depth fits offset bounded).size ≤
      4 * (frame.programAt physical oracles callback tree depth fits offset bounded).eventCost.card
        + leafOverhead := by
  induction tree generalizing depth offset with
  | skip remaining =>
      simpa only [programAt, UnitaryCircuit.unitaryCircuit_identity_size,
        UnitaryCircuit.identity_eventCost, Multiset.card_zero, Nat.mul_zero, Nat.zero_add]
        using overheadPositive
  | leaf => simpa only [programAt] using leaves _
  | @fork remaining left right leftIH rightIH =>
      have leftSize := GateSpec.gateSpec_programList_size physical oracles
        (frame.leftGates depth (by omega))
      have leftCard := GateSpec.programList_eventCost_card (layout := physical) (oracles := oracles)
        (frame.leftGates depth (by omega))
      change _ = 7 at leftSize
      change _ = 3 at leftCard
      have nextSize : ((frame.nextGate depth (by omega)).program physical oracles).size = 1 := rfl
      have clearSize :
          ((frame.clearGate depth (by omega)).program physical oracles).size = 1 := rfl
      have nextCard :
          ((frame.nextGate depth (by omega)).program physical oracles).eventCost.card = 1 := rfl
      have clearCard :
          ((frame.clearGate depth (by omega)).program physical oracles).eventCost.card = 1 := rfl
      have leftBound := leftIH (depth + 1) (by omega) offset (left_bound bounded)
      have rightBound := rightIH (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded)
      dsimp only [programAt]
      simp only [UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.seq_eventCost,
        Multiset.card_add, leftSize, nextSize, clearSize, leftCard, nextCard, clearCard]
      omega

/-- The actual stored selector counts skipped identities and both syntax subtrees. -/
lemma program_size_le_of_leaf_bound (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (callback : Fin (2 ^ width) → UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (tree : SelectorTrie width) (leafOverhead : Nat)
    (overheadPositive : 1 ≤ leafOverhead) (overheadLimit : leafOverhead ≤ 7)
    (leaves : ∀ label, (callback label).size ≤ 4 * (callback label).eventCost.card + leafOverhead) :
    (frame.program physical oracles callback tree).size ≤
      4 * (frame.program physical oracles callback tree).eventCost.card + leafOverhead :=
  frame.programAt_size_le physical oracles callback leafOverhead overheadPositive overheadLimit
    leaves tree 0 (by omega) 0 (by omega)

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
