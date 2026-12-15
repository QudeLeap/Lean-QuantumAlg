/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Mask
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.PreparationSize
import all QuantumAlg.Components.Classical.BitWidth.Clog.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the paid masked-capacity residue sample -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma clog_fold_size (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) :
    (BitWidth.Clog.fold (model := model) input threshold output flag exponents).size =
      exponents.length * (4 * width + 8) + 1 := by
  induction exponents with
  | nil =>
      simp only [BitWidth.Clog.fold, Circuit.circuit_id_size, List.length_nil, Nat.zero_mul,
        Nat.zero_add]
  | cons exponent rest ih =>
      have compare : (BitWidth.Clog.compareAndIncrement (model := model)
        input threshold output flag).size = 5 := rfl
      rw [BitWidth.Clog.fold, Circuit.circuit_seq_size, BitWidth.Clog.round,
        Circuit.circuit_seq_size, ConstantWord.constantWord_size, compare, ih, List.length_cons]
      ring

private def maskSize (width : Nat) : Nat :=
  (width + 1) * (4 * (width + 1) + 8) + 4 * (width + 1) + 18

private lemma mask_size (refs : Mask.Refs ctx width) :
    (Mask.code (model := model) refs).size = maskSize width := by
  have logarithm :
      (BitWidth.Clog.circuit (model := model)
        width refs.modulus refs.counter refs.activeWidth refs.flag).size =
      (width + 1) * (4 * (width + 1) + 8) + 4 * (width + 1) + 3 := by
    rw [BitWidth.Clog.circuit, Circuit.circuit_seq_size, ConstantWord.constantWord_size,
      clog_fold_size, List.length_range]
    ring
  change 1 + (1 + (BitWidth.Clog.circuit (model := model)
    width refs.modulus refs.counter refs.activeWidth refs.flag).size + 3) + 10 = _
  rw [logarithm]
  unfold maskSize
  omega

private lemma slot_size (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    (slot (model := model) sample proposal mask shared scratch).size = 6 * width + 21 := by
  have decoded :
      (TerminalDecode.intoFromBitRefs (model := model) .littleEndian
        (PackedSample.proposalRefs sample proposal) scratch.candidate).size = 6 * width + 1 := by
    rw [TerminalDecode.intoFromBitRefs, TerminalDecode.foldBitRefs_size, List.length_ofFn]
  have choose := Retained.selector_size (model := model) (Proposal.selectorInputs scratch)
    shared.selector
  change 1 + (1 + (TerminalDecode.intoFromBitRefs (model := model) .littleEndian
    (PackedSample.proposalRefs sample proposal) scratch.candidate).size + 9) +
    (FirstAccepted.circuit (model := model) (Proposal.selectorInputs scratch) shared.selector).size
      = _
  rw [decoded, choose]
  omega

private lemma fold_size (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width)) (shared : Proposal.SharedRefs ctx width)
    (scratch : Proposal.ScratchRefs ctx width) (proposals : List (Fin residueProposalCount)) :
    (fold (model := model) sample mask shared scratch proposals).size =
      proposals.length * (6 * width + 22) + 1 := by
  induction proposals with
  | nil =>
      simp only [fold, Circuit.circuit_id_size, List.length_nil, Nat.zero_mul, Nat.zero_add]
  | cons proposal remaining ih =>
      rw [fold, Circuit.circuit_seq_size, slot_size, ih, List.length_cons]
      ring

private lemma prepareBody_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width)) :
    (prepareBody (model := model) modulus sample output).size =
      maskSize width + 96 * width + 409 := by
  let inside := maskContext ctx width
  let refs := maskRefs modulus
  let liftedSample := Layout.underRead
    (sample.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let liftedOutput := Layout.underWrite
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let proposals := List.ofFn (fun proposal : Fin residueProposalCount => proposal)
  let scanWord := fold (model := model) liftedSample (FirstAccepted.cellRead refs.mask)
    (Layout.shared inside width) (Layout.scratch inside width) proposals
  let decisionWord := Decision.circuit (model := model)
    (Layout.shared inside width) (Layout.scratch inside width)
    (Layout.gcdResultCell inside width) liftedOutput
  have scanned : scanWord.size = proposals.length * (6 * width + 22) + 1 :=
    fold_size liftedSample (FirstAccepted.cellRead refs.mask) _ _ proposals
  have length : proposals.length = 16 := List.length_ofFn
  have decided : decisionWord.size = 52 := Retained.decision_size _ _ _ liftedOutput
  have masked : (Mask.code (model := model) refs).size = maskSize width :=
    mask_size refs
  change 1 + (Mask.code (model := model) refs).size +
    (1 + 1 + (1 + scanWord.size + decisionWord.size)) = _
  rw [scanned, length, decided, masked]
  ring

/-- Count the actual random workspace, mask, sixteen slots and complete factor decision. -/
def drawCodeSize (width : Nat) : Nat := maskSize width + 96 * width + 424

/-- Every stored constructor is charged for the same paid source used by the phase query. -/
lemma draw_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width)) :
    (draw (model := model) modulus sample output).size = drawCodeSize width := by
  have random : (BitWord.Random.code (execution := model) sample).size = 2 := rfl
  rw [draw, Circuit.circuit_seq_size, random, prepare, Circuit.circuit_workspace_size,
    Retained.scopes_size, prepareBody_size]
  unfold drawCodeSize
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
