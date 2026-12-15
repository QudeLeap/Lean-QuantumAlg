/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Execution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Readout

/-!
# The actual caller-stored capacity sampler result

The fixed layout supplies all key separation, the zero comparison endpoint
and the initially empty selector. Reopening the same lexical scopes exposes
the actual parameter in its original caller cell.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

omit [BitWord.Selected model] in
private lemma mask_key_free {shape : CShape} (input : CInputRef ctx shape) :
    ctx.canonicalFreshKey ∉ input.storageKeys :=
  fun present => ctx.canonicalFreshKey_fresh (input.storageKeys_subset_context present)

omit [BitWord.Selected model] in
private lemma internal_not_mask (index : Fin 11) :
    Layout.samplerCellKey (maskContext ctx width) width index ≠ ctx.canonicalFreshKey := by
  let head := CWriteRef.workspaceHead ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  have free := Layout.samplerLayout_original_free (width := width)
    (FirstAccepted.cellRead head) index
  rw [Layout.samplerLayout_underRead_keys] at free
  have key : head.key = ctx.canonicalFreshKey := rfl
  simpa only [FirstAccepted.cellRead, CInputRef.storageKeys, List.mem_singleton, key] using free

omit [BitWord.Selected model] in
private lemma internal_mask_read_free
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Fin 11) :
    Layout.samplerCellKey (maskContext ctx width) width index ∉
      (mask modulus).storageKeys :=
  Layout.samplerLayout_cellRead_free (maskRefs modulus).mask _
    (internal_not_mask (ctx := ctx) (width := width) index)

omit [BitWord.Selected model] in
private lemma actual_mask_read_original
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) {shape : CShape}
    (input : CInputRef ctx shape) : maskReadFree (maskRefs modulus) (liftInput input width) := by
  intro key member
  simp only [maskKeys, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same
  · subst key
    exact Layout.samplerLayout_original_free _ 7
  · subst key
    exact Layout.samplerLayout_original_free _ 10
  · subst key
    exact Layout.samplerLayout_original_free _ 6
  · subst key
    change ctx.canonicalFreshKey ∉ (liftInput input width).storageKeys
    unfold liftInput
    rw [Layout.samplerLayout_underRead_keys, CInputRef.storageKeys_underWorkspace]
    exact mask_key_free input

omit [BitWord.Selected model] in
private lemma actual_mask_read_local
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) {shape : CShape}
    (target : CWriteRef (Layout.context (maskContext ctx width) width) shape)
    (index : Fin 11)
    (actual : target.key = Layout.samplerCellKey (maskContext ctx width) width index)
    (counter : (7 : Fin 11) ≠ index) (capacity : (10 : Fin 11) ≠ index)
    (flag : (6 : Fin 11) ≠ index) :
    maskReadFree (maskRefs modulus) (FirstAccepted.cellRead target) := by
  intro key member
  apply Layout.samplerLayout_cellRead_free target
  rw [actual]
  simp only [maskKeys, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same
  · subst key
    exact Layout.samplerLayout_cellKey_ne _ _ 7 index counter
  · subst key
    exact Layout.samplerLayout_cellKey_ne _ _ 10 index capacity
  · subst key
    exact Layout.samplerLayout_cellKey_ne _ _ 6 index flag
  · subst key
    exact (internal_not_mask (ctx := ctx) (width := width) index).symm

omit [BitWord.Selected model] in
private lemma slot_index (key : StorageKey)
    (member : key ∈ Proposal.slotKeys (shared (ctx := ctx) (width := width))
      (scratch (ctx := ctx) (width := width))) :
    ∃ index : Fin 11, key = Layout.samplerCellKey (maskContext ctx width) width index := by
  let middle := maskContext ctx width
  change key ∈ [Layout.samplerCellKey middle width 8, Layout.samplerCellKey middle width 7,
    Layout.samplerCellKey middle width 6, Layout.samplerCellKey middle width 5,
    Layout.samplerCellKey middle width 4, Layout.samplerCellKey middle width 1,
    Layout.samplerCellKey middle width 0, Layout.samplerCellKey middle width 3,
    Layout.samplerCellKey middle width 2] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with same | same | same | same | same | same | same | same | same
  · exact ⟨8, same⟩
  · exact ⟨7, same⟩
  · exact ⟨6, same⟩
  · exact ⟨5, same⟩
  · exact ⟨4, same⟩
  · exact ⟨1, same⟩
  · exact ⟨0, same⟩
  · exact ⟨3, same⟩
  · exact ⟨2, same⟩

omit [BitWord.Selected model] in
/-- All separation in the paid stored sampler follows from its actual twelve lexical cells. -/
lemma actual_body_separated
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) :
    BodySeparated (model := model) modulus sample := by
  let middle := maskContext ctx width
  let freeModulus := actual_mask_read_original (model := model) modulus modulus
  let freeZero := actual_mask_read_local (model := model) modulus (Layout.gcdResultCell
    middle width) 9 rfl (by decide) (by decide) (by decide)
  refine
    { maskSeparated :=
        { counterModulus := freeModulus _ (by simp [maskKeys])
          widthModulus := freeModulus _ (by simp [maskKeys])
          flagModulus := freeModulus _ (by simp [maskKeys])
          counterWidth := Layout.samplerLayout_cellKey_ne middle width 7 10 (by decide)
          flagWidth := Layout.samplerLayout_cellKey_ne middle width 6 10 (by decide)
          flagCounter := Layout.samplerLayout_cellKey_ne middle width 6 7 (by decide)
          flagMask := internal_not_mask (ctx := ctx) (width := width) 6
          counterMask := internal_not_mask (ctx := ctx) (width := width) 7
          counterZero := freeZero _ (by simp [maskKeys])
          widthZero := freeZero _ (by simp [maskKeys])
          flagZero := freeZero _ (by simp [maskKeys])
          maskZero := freeZero _ (by simp [maskKeys]) }
      maskModulus := freeModulus
      maskSample := actual_mask_read_original (model := model) modulus sample
      maskZero := freeZero
      maskLatch := actual_mask_read_local (model := model) modulus
        (Layout.acceptedCell middle width) 3 rfl (by decide) (by decide) (by decide)
      copyMask := internal_mask_read_free (model := model) modulus 10
      scan := Layout.samplerLayout_scan_separated _
      scanMask := ?_ }
  intro key member
  obtain ⟨index, rfl⟩ := slot_index key member
  exact internal_mask_read_free (model := model) modulus index

omit [BitWord.Selected model] in
/-- Caller reads cross exactly the actual mask and eleven sampler exits. -/
private lemma scopedStore_read {shape : CShape}
    (update : Store (inside (model := model) ctx width) →
      Store (inside (model := model) ctx width))
    (store : Store ctx) (observed : CInputRef ctx shape) :
    (scopedStore (model := model) update store).read observed =
      (update (Layout.pushStore width (store.pushWorkspace ctx.canonicalFreshKey
        (.unsignedWord width) ctx.canonicalFreshKey_fresh))).read
        (liftInput (model := model) observed width) := by
  let entered := store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let lifted := observed.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let updated := update (Layout.pushStore width entered)
  have outer := Store.read_popWorkspace_underWorkspace ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh (Layout.popStore width updated) observed
  have inner := Layout.samplerLayout_pop_read lifted width updated
  exact outer.trans inner

omit [BitWord.Selected model] in
private lemma liftRead_cell {shape : CShape} (output : CWriteRef ctx shape) :
    liftInput (model := model) (FirstAccepted.cellRead output) width =
      FirstAccepted.cellRead (liftWrite (model := model) output width) :=
  Program.underRead_cellRead
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width

/-- The unscoped record writes all components of the original trimmed mathematical draw. -/
lemma prepare_parameter {N extra : Nat} (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CInputRef ctx (SampleShape (extra + modulusBits N)))
    (output : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (store : Store ctx) (draw : Fin (2 ^ (residueProposalCount * (extra + modulusBits N))))
    (storedModulus : (store.read modulus).toNat = N)
    (storedSample : store.read sample = .bits (PackedSample.storedBits draw)) :
    let actual := (prepareStore (model := model) modulus sample output store).read
      (FirstAccepted.cellRead output)
    let source := parameterValue input (split extra (modulusBits N) residueProposalCount draw).2
    actual.first.toNat = source.first.toNat ∧
      actual.second.first.toBool = source.second.first.toBool ∧
      actual.second.second.toNat = source.second.second.toNat := by
  let width := extra + modulusBits N
  let enter := store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let lift {shape : CShape} (observed : CInputRef ctx shape) :=
    observed.underWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
  let inner := Layout.pushStore width enter
  have entered {shape : CShape} (observed : CInputRef ctx shape) :
      inner.read (Layout.underRead (lift observed) width) = store.read observed :=
    (Layout.samplerLayout_push_read (lift observed) width enter).trans
      (Store.read_pushWorkspace_underWorkspace store ctx.canonicalFreshKey
        (.unsignedWord width) ctx.canonicalFreshKey_fresh observed)
  have zero : (inner.read (maskRefs modulus).zero).toNat = 0 := by
    have initialValue := Layout.samplerLayout_push_zero width enter
    exact (congrArg CShape.Value.toNat initialValue).trans
      (by rw [CShape.wordOfNat_val, Nat.zero_mod])
  have empty : (inner.read (FirstAccepted.cellRead (shared (ctx := ctx)
      (width := width)).selector.accepted)).toBool = false :=
    congrArg CShape.Value.toBool (Layout.samplerLayout_push_unaccepted width enter)
  have result := body_parameter (model := model) input modulus sample output
    (actual_body_separated modulus sample) inner draw
    ((congrArg CShape.Value.toNat (entered modulus)).trans storedModulus)
    ((entered sample).trans storedSample) zero empty
  let completed := (bodyStep (model := model) modulus sample output inner).1
  have returned :
      (prepareStore (model := model) modulus sample output store).read
        (FirstAccepted.cellRead output) =
      completed.read (FirstAccepted.cellRead (liftWrite (model := model) output width)) := by
    have scopes := scopedStore_read (model := model) (width := width)
      (fun insideStore => (bodyStep (model := model) modulus sample output insideStore).1)
      store (FirstAccepted.cellRead output)
    exact scopes.trans (congrArg completed.read (liftRead_cell (model := model)
      (width := width) output))
  dsimp only
  rw [returned]
  exact result

/-- The actual sampler preparation preserves all earlier reads outside its parameter destination. -/
lemma prepare_read_other
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width))
    (output : CWriteRef ctx (ParameterShape width)) {shape : CShape}
    (observed : CInputRef ctx shape) (outputFree : output.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (prepareStore (model := model) modulus sample output store).read observed =
      store.read observed := by
  let middle := maskContext ctx width
  let initial := store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  let framed := observed.underWorkspace ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh
  let localRead := Layout.underRead framed width
  let inner := Layout.pushStore width initial
  let refs := maskRefs modulus
  let masked := (Mask.step (model := model) refs inner).1
  let loaded := masked.applyOp (copyModulus refs)
  let scanned := (scannedStep (model := model) modulus sample loaded).1
  let complete := (bodyStep (model := model) modulus sample output inner).1
  have localFree : maskReadFree refs localRead :=
    actual_mask_read_original (model := model) modulus observed
  have outputUnchanged : (liftWrite (model := model) output width).key ∉ localRead.storageKeys := by
    change output.key ∉ (Layout.underRead framed width).storageKeys
    rw [Layout.samplerLayout_underRead_keys, CInputRef.storageKeys_underWorkspace]
    exact outputFree
  have internalFree (index : Fin 11) :=
    Layout.samplerLayout_original_free (width := width) framed index
  have maskSame : masked.read localRead = inner.read localRead :=
    Mask.step_preserves refs inner localRead
      (localFree _ (by simp [maskKeys])) (localFree _ (by simp [maskKeys]))
      (localFree _ (by simp [maskKeys])) (localFree _ (by simp [maskKeys]))
  have copySame : loaded.read localRead = masked.read localRead :=
    Store.read_applyOp_of_not_mem_storageKeys masked (copyModulus refs) localRead (internalFree 10)
  have scanSame : scanned.read localRead = loaded.read localRead :=
    fold_read_other (model := model) (liftInput (model := model) sample width) (mask modulus)
      (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width))
      proposals localRead (fun key member => by
        obtain ⟨index, rfl⟩ := slot_index key member
        exact internalFree index) loaded
  have decisionSame : complete.read localRead = scanned.read localRead :=
    Decision.decision_read_other (model := model) (shared (ctx := ctx) (width := width))
      (scratch (ctx := ctx) (width := width)) (Layout.gcdResultCell middle width)
      (liftWrite (model := model) output width) localRead (internalFree 8) (internalFree 2)
      (internalFree 4) (internalFree 7) (internalFree 6) (internalFree 9) outputUnchanged scanned
  have scopes := scopedStore_read (model := model) (width := width)
    (fun insideStore => (bodyStep (model := model) modulus sample output insideStore).1)
    store observed
  exact scopes.trans (decisionSame.trans (scanSame.trans (copySame.trans
    (maskSame.trans ((Layout.samplerLayout_push_read framed width initial).trans
      (Store.read_pushWorkspace_underWorkspace store ctx.canonicalFreshKey
        (.unsignedWord width) ctx.canonicalFreshKey_fresh observed))))))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
