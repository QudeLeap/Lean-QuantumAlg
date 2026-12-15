/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Depth

/-! # Actual independent native duration of the borrowed-modulus source -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.Source

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler

noncomputable section

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (sample : CInputRef ctx (.bits (residueSamplingBits N)))
  (output : CWriteRef ctx (ParameterShape N))

private abbrev sourceWidth := ShorStyle.Canonical.modulusBits

/-- The actual source counts one sample draw, one resize and the legacy scan and decision. -/
def drawDepthBound (N : Nat) : Nat := 42 * sourceWidth N + 160

private lemma body_unitDepth_le (path : (body N modulus sample output).Path) :
    (body N modulus sample output).depth (fun _ => 1) path ≤ 42 * sourceWidth N + 159 := by
  have scan := Proposal.proposalScan_unit_depth_le (model := Model)
    (Layout.underRead sample (sourceWidth N))
    (Layout.shared ctx (sourceWidth N)) (Layout.scratch ctx (sourceWidth N)) path.1.2
  have decision := Decision.decision_depth_le (model := Model)
    (Layout.shared ctx (sourceWidth N)) (Layout.scratch ctx (sourceWidth N))
    (Layout.gcdResultCell ctx (sourceWidth N)) (Layout.underWrite output (sourceWidth N))
    (fun _ => 1) path.2
  rw [Decision.decisionNativeDepthLimit_unit] at decision
  simp only [ShorStyle.Canonical.residueProposalCount] at scan
  change ((BitWord.instruction (execution := Model) (loadOp N modulus)).depth
    (fun _ => 1) path.1.1 + (borrowedScan N sample).depth (fun _ => 1) path.1.2) +
      (decideParameter N output).depth (fun _ => 1) path.2 ≤ _
  rw [BitWord.bitWord_instruction_depth]
  have scanBound : (borrowedScan N sample).depth (fun _ => 1) path.1.2 ≤
      32 * sourceWidth N + 128 := scan.trans_eq (by ring)
  have decisionBound : (decideParameter N output).depth (fun _ => 1) path.2 ≤
      10 * sourceWidth N + 30 := decision
  omega

/-- The actual paid draw and scoped preparation meet the source's static serial bound. -/
lemma draw_unitDepth_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    (draw N modulus output destination).depth (fun _ => 1) path ≤ drawDepthBound N := by
  change (PackedSample.draw (model := Model) N destination).depth (fun _ => 1) path.1 +
    (body N modulus (FirstAccepted.cellRead destination) output).depth (fun _ => 1) path.2 ≤ _
  rw [PackedSample.packedSample_draw_unit_depth]
  have prepared := body_unitDepth_le N modulus (FirstAccepted.cellRead destination)
    output path.2
  unfold drawDepthBound
  omega

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.Source
