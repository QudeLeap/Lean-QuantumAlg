/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Resources

/-! # Uniform full-height bounds of the actual static selector tree -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorTrie

noncomputable section
open QuantumAlg

/-- All physically stored forks fit the full tree of the same public height. -/
lemma forks_add_one_le_pow {remaining : Nat} (tree : SelectorTrie remaining) :
    tree.forks + 1 ≤ 2 ^ remaining := by
  induction tree with
  | skip remaining => exact Nat.two_pow_pos remaining
  | leaf => exact le_rfl
  | fork left right leftIH rightIH =>
      simp only [SelectorTrie.forks, Nat.pow_succ]
      omega

/-- Pruning cannot create more physical callbacks than the full address domain. -/
lemma leaves_le_pow {remaining : Nat} (tree : SelectorTrie remaining) :
    tree.leaves ≤ 2 ^ remaining := by
  induction tree with
  | skip remaining => exact Nat.zero_le _
  | leaf => exact le_rfl
  | fork left right leftIH rightIH =>
      simp only [SelectorTrie.leaves, Nat.pow_succ]
      omega

/-- A uniform actual callback bound is charged for every possible static address. -/
lemma leafSum_le_pow {width : Nat} (tree : SelectorTrie width)
    (cost : Fin (2 ^ width) → Nat) (bound : Nat) (bounded : ∀ label, cost label ≤ bound) :
    tree.leafSum cost ≤ 2 ^ width * bound :=
  (SelectorTrie.leafSumAt_le tree cost bound bounded 0 (by omega)).trans
    (Nat.mul_le_mul_right bound (leaves_le_pow tree))


end
end QuantumAlg.EncodedBit.WindowLookup.SelectorTrie
