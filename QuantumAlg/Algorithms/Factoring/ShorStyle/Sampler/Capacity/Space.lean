/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Scope.Space
import all QuantumAlg.Components.Classical.BitWidth.Clog.Space
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Space
import all QuantumAlg.Components.Classical.TerminalDecode.Resources

/-! # Live storage of the paid capacity-only sampler -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def Stable (code : Circuit model ctx ctx) : Prop :=
  ∀ (path : code.Path) (visited : RuntimeCtx model.kind),
    visited ∈ code.visitedContexts path → visited = ctx

omit [BitWord.Selected model] in
private lemma Stable.seq {left right : Circuit model ctx ctx} (first : Stable left)
    (second : Stable right) : Stable (left.seq right) := by
  intro path visited present
  change visited ∈ left.visitedContexts path.1 ++ right.visitedContexts path.2 at present
  rcases List.mem_append.mp present with firstVisit | secondVisit
  · exact first path.1 visited firstVisit
  · exact second path.2 visited secondVisit

private lemma Stable.instruction {input output : CShape} (op : ClassicalOp input output ctx ctx) :
    Stable (BitWord.instruction (execution := model) op) :=
  fun _ _ present => List.mem_singleton.mp present

omit [BitWord.Selected model] in
private lemma Stable.id : Stable (Circuit.id (model := model) ctx) :=
  fun _ _ present => List.mem_singleton.mp present

omit [BitWord.Selected model] in
private lemma Stable.ifBit {flag : CInputRef ctx .bit} {left right : Circuit model ctx ctx}
    (yes : Stable left) (no : Stable right) : Stable (.ifBit flag left right) := by
  intro path visited present
  change left.Path ⊕ right.Path at path
  cases path with
  | inl selected => exact yes selected visited present
  | inr selected => exact no selected visited present

omit [BitWord.Selected model] in
private lemma Stable.iterate {count : Nat} {body : Circuit model ctx ctx}
    (bounded : Stable body) : Stable (.iterate count body) := by
  intro path visited present
  change visited ∈
    ctx :: (List.ofFn (fun index : Fin count => body.visitedContexts (path index))).flatten
    at present
  rcases List.mem_cons.mp present with same | rest
  · exact same
  · obtain ⟨contexts, member, visit⟩ := List.mem_flatten.mp rest
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact bounded (path index) visited visit

private lemma maskRound_stable (refs : Mask.Refs ctx width) :
    Stable (Mask.round (model := model) refs) :=
  Stable.seq (Stable.instruction _) (Stable.ifBit (Stable.seq (Stable.instruction _)
    (Stable.seq (Stable.instruction _) (Stable.instruction _))) Stable.id)

private lemma mask_stable (refs : Mask.Refs ctx width) :
    Stable (Mask.code (model := model) refs) := by
  refine Stable.seq (Stable.seq ?_ (Stable.seq (Stable.instruction _) (Stable.instruction _)))
    (Stable.iterate (maskRound_stable refs))
  exact BitWidth.Clog.runtimeClog_circuit_visited width refs.modulus refs.counter
    refs.activeWidth refs.flag

private lemma slot_stable (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    Stable (slot (model := model) sample proposal mask shared scratch) := by
  refine Stable.seq (Stable.seq ?_ (Stable.seq (Stable.instruction _) ?_))
    (FirstAccepted.firstAccepted_visited (Proposal.selectorInputs scratch) shared.selector)
  · exact TerminalDecode.terminalDecode_fold_visited scratch.candidate
      (List.ofFn (fun index => PackedSample.proposalRefs sample proposal
        (TerminalDecode.sourceIndex .littleEndian index)))
  · exact Stable.seq (Stable.instruction _) (Stable.seq (Stable.instruction _)
      (Stable.seq (Stable.instruction _) (Stable.instruction _)))

private lemma fold_stable (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width)
    (proposals : List (Fin residueProposalCount)) :
    Stable (fold (model := model) sample mask shared scratch proposals) := by
  induction proposals with
  | nil => exact Stable.id
  | cons proposal rest induction =>
      exact Stable.seq (slot_stable sample proposal mask shared scratch) induction

/-- The original sampler scope and native GCD plus the one new capacity mask word. -/
def additionalSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.ofShape (.bits (10 * width + 14))

private lemma additional_split (kind : ProblemKind) (width : Nat) :
    additionalSpace kind width =
      SpacePool.ofShape (.unsignedWord width) + Layout.cellSpace kind width +
        NumberTheory.GCD.lexicalAdditionalSpace kind (width + 1) := by
  apply SpacePool.ext
  intro axis
  cases axis <;>
    simp [additionalSpace, Layout.cellSpace, NumberTheory.GCD.lexicalAdditionalSpace,
      SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma prepareBody_resident (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (prepareBody (model := model) modulus sample output).Path) :
    (prepareBody (model := model) modulus sample output).peakResidentSpace path ≤
      (Layout.context (maskContext ctx width) width).residentSpace +
        NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) := by
  let inside := maskContext ctx width
  let lifted := Layout.underRead
    (sample.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let liftedOutput := Layout.underWrite
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let mask := maskRefs modulus
  let scan := fold (model := model) lifted (FirstAccepted.cellRead mask.mask)
    (Layout.shared inside width) (Layout.scratch inside width)
      (List.ofFn (fun proposal : Fin residueProposalCount => proposal))
  have stable : Stable scan := fold_stable _ _ _ _ _
  have before : (Layout.context inside width).residentSpace ≤
      (Layout.context inside width).residentSpace +
        NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) :=
    fun axis => Nat.le_add_right _ _
  let masked := Mask.code (model := model) mask
  let copy := BitWord.instruction (execution := model) (copyModulus mask)
  let decision := Decision.circuit (model := model) (Layout.shared inside width)
    (Layout.scratch inside width) (Layout.gcdResultCell inside width) liftedOutput
  let budget := (Layout.context inside width).residentSpace +
    NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1)
  have maskBound : masked.peakResidentSpace path.1 ≤ budget :=
    Circuit.peakResidentSpace_le_of_visited masked path.1 budget
      (fun visited present => (mask_stable mask path.1 visited present) ▸ before)
  have copyBound : copy.peakResidentSpace path.2.1 ≤ budget :=
    (Circuit.peakResidentSpace_classical
      (BitWord.selectedApplication (execution := model) (copyModulus mask)) path.2.1).le.trans
      before
  have scanBound : scan.peakResidentSpace path.2.2.1 ≤ budget :=
    Circuit.peakResidentSpace_le_of_visited scan path.2.2.1 budget
      (fun visited present => (stable path.2.2.1 visited present) ▸ before)
  have decisionBound : decision.peakResidentSpace path.2.2.2 ≤ budget :=
    Decision.decision_resident_le (Layout.shared inside width) (Layout.scratch inside width)
      (Layout.gcdResultCell inside width) liftedOutput path.2.2.2
  refine (Circuit.peakResidentSpace_seq masked (copy.seq (scan.seq decision)) path).le.trans
    (SpacePool.max_le maskBound ?_)
  refine (Circuit.peakResidentSpace_seq copy (scan.seq decision) path.2).le.trans
    (SpacePool.max_le copyBound ?_)
  exact (Circuit.peakResidentSpace_seq scan decision path.2.2).le.trans
    (SpacePool.max_le scanBound decisionBound)

/-- Every live resident cell of the actual draw fits the original scopes and one mask word. -/
lemma draw_resident_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (draw (model := model) modulus sample output).Path) :
    (draw (model := model) modulus sample output).peakResidentSpace path ≤
      ctx.residentSpace + additionalSpace model.kind width := by
  let input := FirstAccepted.cellRead sample
  let inside := maskContext ctx width
  have full : (Layout.context inside width).residentSpace +
      NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) =
        ctx.residentSpace + additionalSpace model.kind width := by
    rw [Layout.samplerLayout_residentSpace]
    unfold inside maskContext
    rw [RuntimeCtx.residentSpace_addWorkspace, additional_split]
    ac_rfl
  have outer : ctx.residentSpace ≤ ctx.residentSpace + additionalSpace model.kind width :=
    fun axis => Nat.le_add_right _ _
  have body := prepareBody_resident modulus input output path.2
  rw [full] at body
  have inner : (Layout.context inside width).residentSpace ≤
      ctx.residentSpace + additionalSpace model.kind width := by
    rw [← full]
    exact fun axis => Nat.le_add_right _ _
  let inputs := prepareBody (model := model) modulus input output
  let scopes := Program.scopes inside width inputs
  let prepared := Circuit.workspace ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh scopes
  have scopesBound := Program.samplerScopes_resident_le width inputs path.2 _ inner body
  have preparedBound := (Circuit.peakResidentSpace_workspace ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh scopes path.2).le.trans
      (SpacePool.max_le outer scopesBound)
  let drawn := BitWord.Random.code (execution := model) sample
  have drawnBound := (BitWord.Random.randomCode_peakResidentSpace sample path.1).le.trans outer
  exact (Circuit.peakResidentSpace_seq drawn prepared path).le.trans
    (SpacePool.max_le drawnBound preparedBound)

private lemma prepareBody_auxiliary (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (prepareBody (model := model) modulus sample output).Path) :
    (prepareBody (model := model) modulus sample output).peakAuxiliarySpace path ≤
      (Layout.context (maskContext ctx width) width).auxiliarySpace +
        NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) := by
  let inside := maskContext ctx width
  let lifted := Layout.underRead
    (sample.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let liftedOutput := Layout.underWrite
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let mask := maskRefs modulus
  let scan := fold (model := model) lifted (FirstAccepted.cellRead mask.mask)
    (Layout.shared inside width) (Layout.scratch inside width)
      (List.ofFn (fun proposal : Fin residueProposalCount => proposal))
  have stable : Stable scan := fold_stable _ _ _ _ _
  have before : (Layout.context inside width).auxiliarySpace ≤
      (Layout.context inside width).auxiliarySpace +
        NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) :=
    fun axis => Nat.le_add_right _ _
  let masked := Mask.code (model := model) mask
  let copy := BitWord.instruction (execution := model) (copyModulus mask)
  let decision := Decision.circuit (model := model) (Layout.shared inside width)
    (Layout.scratch inside width) (Layout.gcdResultCell inside width) liftedOutput
  let budget := (Layout.context inside width).auxiliarySpace +
    NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1)
  have maskBound : masked.peakAuxiliarySpace path.1 ≤ budget :=
    Circuit.peakAuxiliarySpace_le_of_visited masked path.1 budget
      (fun visited present => (mask_stable mask path.1 visited present) ▸ before)
  have copyBound : copy.peakAuxiliarySpace path.2.1 ≤ budget :=
    (Circuit.peakAuxiliarySpace_classical
      (BitWord.selectedApplication (execution := model) (copyModulus mask)) path.2.1).le.trans
      before
  have scanBound : scan.peakAuxiliarySpace path.2.2.1 ≤ budget :=
    Circuit.peakAuxiliarySpace_le_of_visited scan path.2.2.1 budget
      (fun visited present => (stable path.2.2.1 visited present) ▸ before)
  have decisionBound : decision.peakAuxiliarySpace path.2.2.2 ≤ budget :=
    Decision.decision_auxiliary_le (Layout.shared inside width) (Layout.scratch inside width)
      (Layout.gcdResultCell inside width) liftedOutput path.2.2.2
  refine (Circuit.peakAuxiliarySpace_seq masked (copy.seq (scan.seq decision)) path).le.trans
    (SpacePool.max_le maskBound ?_)
  refine (Circuit.peakAuxiliarySpace_seq copy (scan.seq decision) path.2).le.trans
    (SpacePool.max_le copyBound ?_)
  exact (Circuit.peakAuxiliarySpace_seq scan decision path.2.2).le.trans
    (SpacePool.max_le scanBound decisionBound)

/-- Every live auxiliary cell of the actual draw fits the original scopes and one mask word. -/
lemma draw_auxiliary_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width)) (output : CWriteRef ctx (ParameterShape width))
    (path : (draw (model := model) modulus sample output).Path) :
    (draw (model := model) modulus sample output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + additionalSpace model.kind width := by
  let input := FirstAccepted.cellRead sample
  let inside := maskContext ctx width
  have full : (Layout.context inside width).auxiliarySpace +
      NumberTheory.GCD.lexicalAdditionalSpace model.kind (width + 1) =
        ctx.auxiliarySpace + additionalSpace model.kind width := by
    rw [Layout.samplerLayout_auxiliarySpace]
    unfold inside maskContext
    rw [RuntimeCtx.auxiliarySpace_addWorkspace, additional_split]
    ac_rfl
  have outer : ctx.auxiliarySpace ≤ ctx.auxiliarySpace + additionalSpace model.kind width :=
    fun axis => Nat.le_add_right _ _
  have body := prepareBody_auxiliary modulus input output path.2
  rw [full] at body
  have inner : (Layout.context inside width).auxiliarySpace ≤
      ctx.auxiliarySpace + additionalSpace model.kind width := by
    rw [← full]
    exact fun axis => Nat.le_add_right _ _
  let inputs := prepareBody (model := model) modulus input output
  let scopes := Program.scopes inside width inputs
  let prepared := Circuit.workspace ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh scopes
  have scopesBound := Program.samplerScopes_auxiliary_le width inputs path.2 _ inner body
  have preparedBound := (Circuit.peakAuxiliarySpace_workspace ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh scopes path.2).le.trans
      (SpacePool.max_le outer scopesBound)
  let drawn := BitWord.Random.code (execution := model) sample
  have drawnBound := (BitWord.Random.randomCode_peakAuxiliarySpace sample path.1).le.trans outer
  exact (Circuit.peakAuxiliarySpace_seq drawn prepared path).le.trans
    (SpacePool.max_le drawnBound preparedBound)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
