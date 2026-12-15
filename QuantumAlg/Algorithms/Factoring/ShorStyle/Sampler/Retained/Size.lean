/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.PreparationSize
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Run
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Scan
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Components.Classical.Model.BitWord.Random
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the actual sixteen-proposal retained sampler -/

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

private lemma program_size (N : Nat) (sample : CInputRef ctx (.bits (residueSamplingBits N)))
    (out : CWriteRef ctx (ParameterShape (modulusBits N))) :
    (Program.circuit (model := model) N sample out).size = 100 * modulusBits N + 391 := by
  have scan : (Scan.circuit (model := model) N sample).size = 100 * modulusBits N + 327 := by
    rw [Scan.circuit, Circuit.circuit_seq_size, Scan.loader, ConstantWord.constantWord_size,
      Proposal.scan, proposals_size, List.length_ofFn]
    change 1 + (4 * (modulusBits N + 1) + 1) +
      (16 * (6 * modulusBits N + 20) + 1) = _
    omega
  have nested : (Program.inner (model := model) N sample out).size = 100 * modulusBits N + 380 := by
    rw [Program.inner, Circuit.circuit_seq_size, scan, decision_size]
    omega
  rw [Program.circuit, scopes_size, nested]
  omega

/-- The independent width allowance counts both decision arms, all proposals and real allocation. -/
public def codeSizeLimit (width : Nat) : Nat := 100 * width + 398

/-- Exact stored size of the actual retained native sampler, including its random workspace. -/
lemma run_codeSize (ctx : RuntimeCtx model.kind) (N : Nat) :
    (run (model := model) ctx N).code.size = codeSizeLimit (modulusBits N) := by
  have prepared := program_size (model := model) N
    (FirstAccepted.cellRead (sampleRef ctx N)) (parameterRef ctx N)
  have allocated : (allocation (model := model) ctx N).size = 3 := rfl
  have random : (PackedSample.draw (model := model) N (sampleRef ctx N)).size = 2 := rfl
  change (circuit (model := model) ctx N).size = _
  rw [circuit, Circuit.circuit_seq_size, allocated, body, Circuit.circuit_seq_size, random,
    prepared]
  unfold codeSizeLimit
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
