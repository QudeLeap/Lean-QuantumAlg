/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.FirstOne.ManyDirty.Resources
import all QuantumAlg.Util.List.PriorityTree.Work

/-! # Polynomial resources for the real arbitrary-bank first-one encoder -/

namespace QuantumAlg.EncodedBit.FirstOne

noncomputable section

private lemma test_length (count : Nat) : (manyDirtyTrace count).length ≤ 6 * count + 1 := by
  unfold manyDirtyTrace
  split_ifs <;> simp only [List.length_append, List.length_replicate, List.length_singleton] <;>
    omega

private lemma emitter_length {count : Nat} (outputWidth : Nat)
    (tree : ListPriority.Tree (Fin count)) :
    (policyEmitterTrace manyDirtyTrace outputWidth tree).length ≤
      12 * tree.testVolume + 4 * tree.forks + outputWidth * tree.leaves.length := by
  induction tree with
  | empty => exact Nat.zero_le _
  | leaf label =>
      simpa only [policyEmitterTrace, List.length_replicate, ListPriority.Tree.testVolume,
        ListPriority.Tree.forks, ListPriority.Tree.leaves, List.length_singleton,
        Nat.mul_zero, Nat.zero_add, Nat.mul_one] using
          Word.constantOneIndices_length_le (Frame.leafMask (outputWidth := outputWidth) label)
  | fork higher lower higherBound lowerBound =>
      have test := test_length higher.leaves.length
      simp only [policyEmitterTrace, List.length_append, List.length_cons, List.length_nil,
        ListPriority.Tree.testVolume, ListPriority.Tree.forks, ListPriority.Tree.leaves]
      simp only [Nat.mul_add]
      omega

lemma encoder_trace_length (count outputWidth height : Nat) (capacity : count ≤ 2 ^ height) :
    (policyEncoderTrace manyDirtyTrace count outputWidth height).length ≤
      outputWidth + 12 * count * height + 4 * count + outputWidth * count := by
  have sentinel := Word.constantOneIndices_length_le (BitVec.ofNat outputWidth count).toFin
  have emitter := emitter_length outputWidth (Frame.priorityTree count height)
  have volume := ListPriority.Tree.balanced_testVolume_le height (List.finRange count)
    (by simpa only [List.length_finRange] using capacity)
  have forks := ListPriority.Tree.balanced_forks_le height (List.finRange count)
  simp only [List.length_finRange] at volume forks
  change (Frame.priorityTree count height).testVolume ≤ count * height at volume
  change (Frame.priorityTree count height).forks ≤ count - 1 at forks
  rw [Frame.priorityTree_leaves capacity, List.length_finRange] at emitter
  rw [policyEncoderTrace, List.length_append, List.length_replicate]
  have scaled := Nat.mul_le_mul_left 12 volume
  rw [← Nat.mul_assoc] at scaled
  omega

namespace Frame.BorrowedBank

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {count outputWidth depth bankWidth : Nat} {frame : Frame encoding count outputWidth depth}
  (bank : frame.BorrowedBank bankWidth)

lemma encoder_card_bound (height : Nat) (capacity : count ≤ 2 ^ height) (fits : height ≤ depth) :
    (bank.policy.encoderProgram height capacity fits).eventCost.card ≤
      outputWidth + 12 * count * height + 4 * count + outputWidth * count := by
  rw [bank.manyDirtyEncoder_eventCost]
  simpa only [ResourcePool.ofList, Multiset.coe_card] using
    encoder_trace_length count outputWidth height capacity

lemma encoder_time_bound (height : Nat) (capacity : count ≤ 2 ^ height) (fits : height ≤ depth) :
    (bank.policy.encoderProgram height capacity fits).evaluatedEventDepth
      Resource.Event.quantumDuration ≤
        outputWidth + 12 * count * height + 4 * count + outputWidth * count := by
  rw [bank.manyDirtyEncoder_quantumDuration]
  exact encoder_trace_length count outputWidth height capacity

end Frame.BorrowedBank
end
end QuantumAlg.EncodedBit.FirstOne
