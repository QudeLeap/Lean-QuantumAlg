/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.PreparationSize
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the actual retained-sampler proposal scan -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained

open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width count : Nat}

private lemma slot_size (sample : CInputRef ctx (.bits (count * width))) (proposal : Fin count)
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    (Proposal.slot (model := model) sample proposal shared scratch).size = 6 * width + 19 := by
  have decoded :
      (TerminalDecode.intoFromBitRefs (model := model) .littleEndian
        (PackedSample.proposalRefs sample proposal) scratch.candidate).size = 6 * width + 1 := by
    rw [TerminalDecode.intoFromBitRefs, TerminalDecode.foldBitRefs_size, List.length_ofFn]
  rw [Proposal.slot, Circuit.circuit_seq_size, selector_size,
    Proposal.prefixBody, Circuit.circuit_seq_size, decoded]
  have comparisons : (Proposal.comparisonBody (model := model) shared scratch).size = 7 := rfl
  omega

private lemma proposals_size (sample : CInputRef ctx (.bits (count * width)))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (proposals : List (Fin count)) :
    (Proposal.foldSlots (model := model) sample shared scratch proposals).size =
      proposals.length * (6 * width + 20) + 1 := by
  induction proposals with
  | nil =>
      simp only [Proposal.foldSlots, Circuit.circuit_id_size, List.length_nil, Nat.zero_mul,
        Nat.zero_add]
  | cons proposal remaining ih =>
      rw [Proposal.foldSlots, Circuit.circuit_seq_size, slot_size, ih, List.length_cons]
      ring

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
