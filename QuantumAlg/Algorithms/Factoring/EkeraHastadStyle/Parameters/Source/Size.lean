/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Runtime
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size.Proposals
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.PreparationSize
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the actual borrowed-modulus source -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource

noncomputable section

open Execution ClassicalRoutines
open ShorStyle.Canonical.Sampler

private lemma proposalScan_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width count : Nat}
    (sample : CInputRef ctx (.bits (count * width)))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    (Proposal.scan (model := model) sample shared scratch).size =
      count * (6 * width + 20) + 1 := by
  rw [Proposal.scan, Retained.proposals_size, List.length_ofFn]

private lemma packedDraw_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (N : Nat)
    (sample : CWriteRef ctx (.bits (residueSamplingBits N))) :
    (PackedSample.draw (model := model) N sample).size = 2 := rfl

variable (oracle : OracleModel)

local notation "SamplerModel" => StoredTarget.targetModel oracle

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (output : CWriteRef ctx (ParameterShape N))

private lemma storedBody_size (sample : CInputRef ctx (.bits (residueSamplingBits N))) :
    (body oracle N modulus sample output).size = 96 * ShorStyle.Canonical.modulusBits N + 376 := by
  let width := ShorStyle.Canonical.modulusBits N
  have scans : (borrowedScan oracle N sample).size = 16 * (6 * width + 20) + 1 :=
    proposalScan_size (model := SamplerModel) (Layout.underRead sample width)
      (Layout.shared ctx width) (Layout.scratch ctx width)
  have decisions : (decideParameter oracle N output).size = 52 := Retained.decision_size _ _ _ _
  rw [body, Circuit.circuit_seq_size, Circuit.circuit_seq_size, scans, decisions]
  simp only [BitWord.instruction, Circuit.circuit_classical_size]
  omega

/-- All original proposal and decision arms are counted, with one actual resize instruction. -/
lemma draw_size (sample : CWriteRef ctx (.bits (residueSamplingBits N))) :
    (draw oracle N modulus output sample).size = 96 * ShorStyle.Canonical.modulusBits N + 390 := by
  rw [draw, Circuit.circuit_seq_size, packedDraw_size, Retained.scopes_size, storedBody_size]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource
