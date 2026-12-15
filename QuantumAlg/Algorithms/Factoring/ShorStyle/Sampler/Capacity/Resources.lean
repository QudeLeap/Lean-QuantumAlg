/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Mask.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Resources

/-! # Native pool of the actual runtime-width Shor draw and mask preparation -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def charge (label : Resource.ClassicalOpLabel) : ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    label))

private def prefixBudget (width : Nat) : ResourcePool model :=
  TerminalDecode.envelope (model := model) width +
    (charge (.wordBinary .bitAnd width) +
      ResourcePool.ofList (Proposal.comparisonEvents model width))

private def slotBudget (width : Nat) : ResourcePool model :=
  prefixBudget (model := model) width + FirstAccepted.nativeEnvelope model width

private def prepareBudget (width : Nat) : ResourcePool model :=
  Mask.eventBudget (model := model) width +
    (charge (.wordUnary .copy (width + 1)) +
      (ResourcePool.scale residueProposalCount (slotBudget (model := model) width) +
        Decision.nativeEnvelope model width))

/-- One actual packed draw, a native modulus mask, the original scans and the complete decision. -/
def drawBudget (width : Nat) : ResourcePool model :=
  charge (.randomBits (residueProposalCount * width)) + prepareBudget (model := model) width

private lemma prefix_pool_le (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (path : (maskedPrefix (model := model) sample proposal mask shared scratch).Path) :
    (maskedPrefix (model := model) sample proposal mask shared scratch).resourcePool path ≤
      prefixBudget (model := model) width := by
  let decode := TerminalDecode.intoFromBitRefs (model := model) .littleEndian
    (PackedSample.proposalRefs sample proposal) scratch.candidate
  change ResourcePool.ofList (decode.eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (Mask.lowOp mask scratch.candidate)).eventTrace
      path.2.1 ++
      (Proposal.comparisonBody (model := model) shared scratch).eventTrace path.2.2)) ≤ _
  rw [Proposal.proposalComparison_eventTrace, BitWord.bitWord_instruction_eventTrace,
    ResourcePool.ofList_append, ResourcePool.ofList_append]
  refine add_le_add ?_ le_rfl
  change decode.resourcePool path.1 ≤ TerminalDecode.envelope (model := model) width
  exact TerminalDecode.terminalDecode_intoFromBitRefs_pool_le (model := model) .littleEndian
    (PackedSample.proposalRefs sample proposal) scratch.candidate path.1

private lemma slot_pool_le (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (path : (slot (model := model) sample proposal mask shared scratch).Path) :
    (slot (model := model) sample proposal mask shared scratch).resourcePool path ≤
      slotBudget (model := model) width := by
  change ResourcePool.ofList
    ((maskedPrefix (model := model) sample proposal mask shared scratch).eventTrace path.1 ++
      (FirstAccepted.circuit (model := model) (Proposal.selectorInputs scratch)
        shared.selector).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (prefix_pool_le sample proposal mask shared scratch path.1)
    (FirstAccepted.firstAccepted_pool_le (Proposal.selectorInputs scratch) shared.selector path.2)

private lemma fold_pool_le (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (proposals : List (Fin residueProposalCount)) :
    ∀ path : (fold (model := model) sample mask shared scratch proposals).Path,
      (fold (model := model) sample mask shared scratch proposals).resourcePool path ≤
        ResourcePool.scale proposals.length (slotBudget (model := model) width) := by
  induction proposals with
  | nil => intro path; exact le_rfl
  | cons proposal later induction =>
      intro path
      let first := slot (model := model) sample proposal mask shared scratch
      let rest := fold (model := model) sample mask shared scratch later
      change ResourcePool.ofList (first.eventTrace path.1 ++ rest.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, List.length_cons, ResourcePool.scale_succ]
      exact add_le_add (slot_pool_le sample proposal mask shared scratch path.1) (induction path.2)

private lemma prepare_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (prepare (model := model) modulus sample output).Path) :
    (prepare (model := model) modulus sample output).resourcePool path ≤
      prepareBudget (model := model) width := by
  let inside := maskContext ctx width
  let refs := maskRefs modulus
  let liftedSample := Layout.underRead
    (sample.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let liftedOutput := Layout.underWrite
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let proposals := List.ofFn (fun proposal : Fin residueProposalCount => proposal)
  let shared := Layout.shared inside width
  let scratch := Layout.scratch inside width
  let scan := fold (model := model) liftedSample (FirstAccepted.cellRead refs.mask)
    shared scratch proposals
  let decision := Decision.circuit (model := model) shared scratch
    (Layout.gcdResultCell inside width) liftedOutput
  change ResourcePool.ofList ((Mask.code (model := model) refs).eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (copyModulus refs)).eventTrace path.2.1 ++
      (scan.eventTrace path.2.2.1 ++ decision.eventTrace path.2.2.2))) ≤ _
  rw [BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_append, ResourcePool.ofList_append]
  refine add_le_add (Mask.code_pool_le refs path.1) (add_le_add le_rfl (add_le_add ?_ ?_))
  · change scan.resourcePool path.2.2.1 ≤ ResourcePool.scale residueProposalCount
      (slotBudget (model := model) width)
    simpa only [proposals, List.length_ofFn] using
      (fold_pool_le liftedSample (FirstAccepted.cellRead refs.mask) shared scratch
        proposals path.2.2.1)
  · exact Decision.decision_pool_le shared scratch (Layout.gcdResultCell inside width)
      liftedOutput path.2.2.2

/-- Both actual source branches are included in the fixed native budget before any draw. -/
lemma draw_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (draw (model := model) modulus sample output).Path) :
    (draw (model := model) modulus sample output).resourcePool path ≤
      drawBudget (model := model) width := by
  change ResourcePool.ofList ((BitWord.Random.code (execution := model) sample).eventTrace path.1 ++
    (prepare (model := model) modulus (FirstAccepted.cellRead sample) output).eventTrace path.2) ≤ _
  rw [BitWord.Random.randomCode_eventTrace, ResourcePool.ofList_append]
  exact add_le_add le_rfl (prepare_pool_le modulus (FirstAccepted.cellRead sample) output path.2)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
