/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Runtime
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Space
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Space

/-! # The paid source uses the same original sampler scratch capacity -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource

open Execution ClassicalRoutines
open ShorStyle.Canonical.Sampler

noncomputable section

variable (oracle : OracleModel)

local notation "SamplerModel" => StoredTarget.targetModel oracle

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (output : CWriteRef ctx (ParameterShape N))

private lemma parameter_resident_le (sample : CInputRef ctx (.bits (residueSamplingBits N)))
    (path : (parameter oracle N modulus sample output).Path) :
    (parameter oracle N modulus sample output).peakResidentSpace path ≤
      ctx.residentSpace + Program.additionalSpace .quantum (modulusBits N) := by
  let width := modulusBits N
  let inner := Layout.context ctx width
  let readModulus := BitWord.instruction (execution := SamplerModel) (loadOp N modulus)
  let scan := borrowedScan oracle N sample
  let decide := decideParameter oracle N output
  let euclidean := NumberTheory.GCD.lexicalAdditionalSpace .quantum (width + 1)
  have loaded : readModulus.peakResidentSpace path.1.1 = inner.residentSpace :=
    SpacePool.max_zero _
  have scanned := Proposal.proposalScan_resident_le (model := SamplerModel)
    (Layout.underRead sample width) (Layout.shared ctx width) (Layout.scratch ctx width) path.1.2
  have decided := Decision.decision_resident_le (model := SamplerModel)
    (Layout.shared ctx width) (Layout.scratch ctx width) (Layout.gcdResultCell ctx width)
    (Layout.underWrite output width) path.2
  have ready := (Circuit.peakResidentSpace_seq readModulus scan path.1).le.trans
    (SpacePool.max_le loaded.le scanned)
  have room : inner.residentSpace ≤ inner.residentSpace + euclidean :=
    le_add_of_nonneg_right zero_le
  have bodyBound := (Circuit.peakResidentSpace_seq (readModulus.seq scan) decide path).le.trans
    (SpacePool.max_le (ready.trans room) decided)
  exact (Program.samplerScopes_resident_le width (body oracle N modulus sample output) path _
    room bodyBound).trans_eq (Program.resident_budget (ctx := ctx) width)

/-- The actual random instruction adds a unit workspace and the existing sampler keeps its cap. -/
lemma draw_resident_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw oracle N modulus output destination).Path) :
    (draw oracle N modulus output destination).peakResidentSpace path ≤
      ctx.residentSpace + Program.additionalSpace .quantum (modulusBits N) := by
  let random := PackedSample.draw (model := SamplerModel) N destination
  let prepared := parameter oracle N modulus (.storage destination.toCStorageRef) output
  have drawn : random.peakResidentSpace path.1 = ctx.residentSpace :=
    BitWord.Random.randomCode_peakResidentSpace (execution := SamplerModel) destination path.1
  have recorded := parameter_resident_le oracle N modulus output
    (.storage destination.toCStorageRef) path.2
  exact (Circuit.peakResidentSpace_seq random prepared path).le.trans
    (SpacePool.max_le (drawn.trans_le (le_add_of_nonneg_right zero_le)) recorded)

private lemma parameter_auxiliary_le (sample : CInputRef ctx (.bits (residueSamplingBits N)))
    (path : (parameter oracle N modulus sample output).Path) :
    (parameter oracle N modulus sample output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + Program.additionalSpace .quantum (modulusBits N) := by
  let width := modulusBits N
  let inner := Layout.context ctx width
  let readModulus := BitWord.instruction (execution := SamplerModel) (loadOp N modulus)
  let scan := borrowedScan oracle N sample
  let decide := decideParameter oracle N output
  let euclidean := NumberTheory.GCD.lexicalAdditionalSpace .quantum (width + 1)
  have loaded : readModulus.peakAuxiliarySpace path.1.1 = inner.auxiliarySpace :=
    SpacePool.max_zero _
  have scanned := Proposal.proposalScan_auxiliary_le (model := SamplerModel)
    (Layout.underRead sample width) (Layout.shared ctx width) (Layout.scratch ctx width) path.1.2
  have decided := Decision.decision_auxiliary_le (model := SamplerModel)
    (Layout.shared ctx width) (Layout.scratch ctx width) (Layout.gcdResultCell ctx width)
    (Layout.underWrite output width) path.2
  have ready := (Circuit.peakAuxiliarySpace_seq readModulus scan path.1).le.trans
    (SpacePool.max_le loaded.le scanned)
  have room : inner.auxiliarySpace ≤ inner.auxiliarySpace + euclidean :=
    le_add_of_nonneg_right zero_le
  have bodyBound := (Circuit.peakAuxiliarySpace_seq (readModulus.seq scan) decide path).le.trans
    (SpacePool.max_le (ready.trans room) decided)
  exact (Program.samplerScopes_auxiliary_le width (body oracle N modulus sample output) path _
    room bodyBound).trans_eq (Program.auxiliary_budget (ctx := ctx) width)

/-- The actual random instruction adds a unit workspace and the existing sampler keeps its cap. -/
lemma draw_auxiliary_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw oracle N modulus output destination).Path) :
    (draw oracle N modulus output destination).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + Program.additionalSpace .quantum (modulusBits N) := by
  let random := PackedSample.draw (model := SamplerModel) N destination
  let prepared := parameter oracle N modulus (.storage destination.toCStorageRef) output
  have drawn : random.peakAuxiliarySpace path.1 = ctx.auxiliarySpace :=
    BitWord.Random.randomCode_peakAuxiliarySpace (execution := SamplerModel) destination path.1
  have recorded := parameter_auxiliary_le oracle N modulus output
    (.storage destination.toCStorageRef) path.2
  exact (Circuit.peakAuxiliarySpace_seq random prepared path).le.trans
    (SpacePool.max_le (drawn.trans_le (le_add_of_nonneg_right zero_le)) recorded)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource
