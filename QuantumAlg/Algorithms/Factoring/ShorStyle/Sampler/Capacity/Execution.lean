/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Scan
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Scope.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Record

/-!
# Actual full Store and Reference record of production of the sampled base

Every caller block passes through the same paid mask construction, original
stored modulus copy, sixteen masked proposals and native GCD decision. The
actual geometry's scope law pushes and pops its real lexical cells.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} {environment : model.Environment}

private abbrev inside (ctx : RuntimeCtx model.kind) (width : Nat) :=
  Layout.context (maskContext ctx width) width

private abbrev liftInput {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (inside (model := model) ctx width) shape :=
  Layout.underRead (input.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh) width

private abbrev liftWrite {shape : CShape} (output : CWriteRef ctx shape) (width : Nat) :
    CWriteRef (inside (model := model) ctx width) shape :=
  Layout.underWrite (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh) width

private abbrev proposals := List.ofFn (fun index : Fin residueProposalCount => index)

variable (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width))
    (output : CWriteRef ctx (ParameterShape width))

private abbrev shared := Layout.shared (maskContext ctx width) width
private abbrev scratch := Layout.scratch (maskContext ctx width) width
private abbrev mask := FirstAccepted.cellRead (maskRefs modulus).mask

private def scanned : Circuit model (inside (model := model) ctx width)
    (inside (model := model) ctx width) :=
  fold (liftInput (model := model) sample width) (mask modulus)
    (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width)) proposals

private def decideCode : Circuit model (inside (model := model) ctx width)
    (inside (model := model) ctx width) :=
  Decision.circuit (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width))
    (Layout.gcdResultCell (maskContext ctx width) width) (liftWrite (model := model) output width)

private def scannedStep (store : Store (inside (model := model) ctx width)) :
    Store (inside (model := model) ctx width) × (scanned (model := model) modulus sample).Path :=
  foldStep (liftInput (model := model) sample width) (mask modulus)
    (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width)) proposals store

private def decisionStep (store : Store (inside (model := model) ctx width)) :
    Store (inside (model := model) ctx width) × (decideCode (model := model) output).Path :=
  Decision.step (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width))
    (Layout.gcdResultCell (maskContext ctx width) width)
    (liftWrite (model := model) output width) store

/-- Chronological native records of the mask, modulus copy, proposals and GCD decision. -/
def bodyStep (store : Store (inside (model := model) ctx width)) :
    Store (inside (model := model) ctx width) ×
      (prepareBody (model := model) modulus sample output).Path :=
  let refs := maskRefs modulus
  let masked := Mask.step (model := model) refs store
  let copied := BitWord.instructionStep (execution := model) (copyModulus refs) masked.1
  let residues := scannedStep modulus sample copied.1
  let decided := decisionStep output residues.1
  (decided.1, (masked.2, (copied.2, (residues.2, decided.2))))

private lemma body_execute (Reference : Register) {History : Type} [Fintype History]
    (state : State (inside (model := model) ctx width) Reference (model.HiddenState × History)) :
    (prepareBody (model := model) modulus sample output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := bodyStep modulus sample output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let refs := maskRefs modulus
  let copy := BitWord.instruction (execution := model) (copyModulus refs)
  let copyStep := BitWord.instructionStep (execution := model) (copyModulus refs)
  let latter := Circuit.seq (scanned (model := model) modulus sample)
    (decideCode (model := model) output)
  let latterStep := Circuit.sequenceStoreRecord (scanned (model := model) modulus sample)
    (decideCode (model := model) output) (scannedStep modulus sample) (decisionStep output)
  refine Circuit.execute_sequenceStoreRecord (Mask.code (model := model) refs)
    (.seq copy latter) environment (Mask.step (model := model) refs)
      (Circuit.sequenceStoreRecord copy latter copyStep latterStep)
      (fun reference _ _ initial => Mask.execute refs reference initial) ?_ Reference state
  intro reference history _ initial
  refine Circuit.execute_sequenceStoreRecord copy latter environment copyStep latterStep
    (fun _ _ _ current => BitWord.bitWord_instruction_execute (copyModulus refs)
      environment current) ?_ reference initial
  intro localReference localHistory _ current
  refine Circuit.execute_sequenceStoreRecord
    (scanned (model := model) modulus sample) (decideCode (model := model) output) environment
    (scannedStep modulus sample) (decisionStep output) ?_ ?_ localReference current
  · intro ref previousHistory _ incoming
    exact fold_execute (liftInput (model := model) sample width) (mask modulus)
      (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width))
      proposals ref incoming
  · intro ref previousHistory _ incoming
    exact Decision.decision_execute (shared (ctx := ctx) (width := width))
      (scratch (ctx := ctx) (width := width)) (Layout.gcdResultCell (maskContext ctx width) width)
      (liftWrite (model := model) output width) ref incoming

private def scopedStore (update : Store (inside (model := model) ctx width) →
    Store (inside (model := model) ctx width)) (store : Store ctx) : Store ctx :=
  let entered := store.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (Layout.popStore width (update (Layout.pushStore width entered)))

/-- The actual twelve lexical cells are entered and released around the genuine body update. -/
def prepareStore (store : Store ctx) : Store ctx :=
  scopedStore (model := model)
    (fun inner => (bodyStep (model := model) modulus sample output inner).1) store

omit [BitWord.Selected model] in
private lemma maskScope_stores
    (body : Circuit model (maskContext ctx width) (maskContext ctx width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (((Circuit.workspace ctx ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh body).execute environment Reference state).mapClassical
      fun record => record.1) =
    ((body.execute environment Reference (state.pushWorkspace ctx.canonicalFreshKey
      (.unsignedWord width) ctx.canonicalFreshKey_fresh)).mapClassical fun record =>
        Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
          record.1) := by
  rw [Circuit.execute_workspace, State.state_popWorkspace_as_mapClassical]
  let executed : ExecutionState
      (Store (maskContext ctx width) × (model.HiddenState × (History × body.Path)))
      (Register.prod ctx.register Reference) :=
    body.execute environment Reference (state.pushWorkspace ctx.canonicalFreshKey
      (.unsignedWord width) ctx.canonicalFreshKey_fresh)
  exact ExecutionState.executionState_mapClassical_comp_instances executed
    (fun entry => (Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh entry.1, entry.2)) Prod.fst

omit [BitWord.Selected model] in
private lemma scoped_program_stores
    (body : Circuit model (inside (model := model) ctx width) (inside (model := model) ctx width))
    (update : Store (inside (model := model) ctx width) →
      Store (inside (model := model) ctx width) × body.Path)
    (execution : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (inside (model := model) ctx width) Reference (model.HiddenState × History)),
      body.execute environment Reference state = state.mapClassical (fun entry =>
        let next := update entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (((Circuit.workspace ctx ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh (Program.scopes (maskContext ctx width) width body)).execute
      environment Reference state).mapClassical fun entry => entry.1) =
    state.mapClassical (fun entry => scopedStore (model := model) (fun store => (update store).1)
      entry.1) := by
  let opened := state.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
  refine (maskScope_stores (environment := environment)
    (Program.scopes (maskContext ctx width) width body) Reference state).trans ?_
  have allocated := Program.samplerScopes_execute (ctx := maskContext ctx width)
    (environment := environment) width body update execution Reference opened
  rw [allocated]
  let framed : ExecutionState (Store (maskContext ctx width) × (model.HiddenState × History))
      (Register.prod ctx.register Reference) := opened
  let advance (entry : Store (maskContext ctx width) × (model.HiddenState × History)) :
      Store (maskContext ctx width) × (model.HiddenState × (History × body.Path)) :=
    let next := update (Layout.pushStore width entry.1)
    (Layout.popStore width next.1, (entry.2.1, (entry.2.2, next.2)))
  let leave (entry : Store (maskContext ctx width) ×
      (model.HiddenState × (History × body.Path))) : Store ctx :=
    Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh entry.1
  refine (ExecutionState.executionState_mapClassical_comp_instances
    (result := inferInstance) framed advance leave).trans ?_
  let enter (entry : Store ctx × (model.HiddenState × History)) :
      Store (maskContext ctx width) × (model.HiddenState × History) :=
    (entry.1.pushWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh, entry.2)
  have initial : framed = state.mapClassical enter :=
    (State.state_pushWorkspace_as_mapClassical ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  refine (congrArg (fun current => current.mapClassical (leave ∘ advance)) initial).trans ?_
  exact ExecutionState.executionState_mapClassical_comp_instances state enter (leave ∘ advance)

/-- The exact caller Store retains its full quantum and Reference density through all scopes. -/
lemma prepare_stores (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (((prepare (model := model) modulus sample output).execute environment Reference
      state).mapClassical fun entry => entry.1) =
    state.mapClassical (fun entry => prepareStore (model := model) modulus sample output entry.1) :=
  scoped_program_stores (environment := environment) (prepareBody (model := model)
    modulus sample output) (bodyStep modulus sample output) (body_execute modulus sample output)
    Reference state

private def maskKeys {kind : ProblemKind} {inner : RuntimeCtx kind}
    (refs : Mask.Refs inner width) :
    List StorageKey := [refs.counter.key, refs.activeWidth.key, refs.flag.key, refs.mask.key]

private def maskReadFree {kind : ProblemKind} {inner : RuntimeCtx kind}
    (refs : Mask.Refs inner width)
    {shape : CShape} (observed : CInputRef inner shape) : Prop :=
  ∀ key ∈ maskKeys refs, key ∉ observed.storageKeys

/-- Separation contracts for the actual mask, loaded modulus and original selector cells. -/
structure BodySeparated
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width)) : Prop where
  maskSeparated : Mask.Separated (maskRefs modulus)
  maskModulus : maskReadFree (maskRefs modulus) (maskRefs modulus).modulus
  maskSample : maskReadFree (maskRefs modulus) (liftInput (model := model) sample width)
  maskZero : maskReadFree (maskRefs modulus) (maskRefs modulus).zero
  maskLatch : maskReadFree (maskRefs modulus) (FirstAccepted.cellRead
    (shared (ctx := ctx) (width := width)).selector.accepted)
  copyMask : (maskRefs modulus).activeWidth.key ∉ (mask modulus).storageKeys
  scan : Proposal.ScanSeparated (liftInput (model := model) sample width)
    (shared (ctx := ctx) (width := width)) (scratch (ctx := ctx) (width := width))
  scanMask : ∀ key ∈ Proposal.slotKeys (shared (ctx := ctx) (width := width))
    (scratch (ctx := ctx) (width := width)), key ∉ (mask modulus).storageKeys

/-- Every component on the real body record belongs to the original trimmed source draw. -/
lemma body_parameter {N extra : Nat} (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CInputRef ctx (SampleShape (extra + modulusBits N)))
    (output : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (separated : BodySeparated (model := model) modulus sample)
    (store : Store (inside (model := model) ctx (extra + modulusBits N)))
    (draw : Fin (2 ^ (residueProposalCount * (extra + modulusBits N))))
    (storedModulus : (store.read (maskRefs modulus).modulus).toNat = N)
    (storedSample : store.read (liftInput (model := model) sample (extra + modulusBits N)) =
      .bits (PackedSample.storedBits draw))
    (zero : (store.read (maskRefs modulus).zero).toNat = 0)
    (empty : (store.read (FirstAccepted.cellRead (shared (ctx := ctx)
      (width := extra + modulusBits N)).selector.accepted)).toBool = false) :
    let actual := (bodyStep (model := model) modulus sample output store).1.read
      (FirstAccepted.cellRead (liftWrite (model := model) output (extra + modulusBits N)))
    let source := parameterValue input (split extra (modulusBits N) residueProposalCount draw).2
    actual.first.toNat = source.first.toNat ∧
      actual.second.first.toBool = source.second.first.toBool ∧
      actual.second.second.toNat = source.second.second.toNat := by
  let width := extra + modulusBits N
  let refs := maskRefs modulus
  let localSample := liftInput (model := model) sample width
  let localShared := shared (ctx := ctx) (width := width)
  let localScratch := scratch (ctx := ctx) (width := width)
  let latch := FirstAccepted.cellRead localShared.selector.accepted
  let masked := (Mask.step (model := model) refs store).1
  let loaded := masked.applyOp (copyModulus refs)
  have fits : N ≤ 2 ^ width := input.register_fits.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_add_left _ _))
  have afterMask {shape : CShape} (observed : CInputRef (inside (model := model)
      ctx width) shape) (free : maskReadFree refs observed) :
      masked.read observed = store.read observed :=
    Mask.step_preserves refs store observed (free _ (by simp [maskKeys]))
      (free _ (by simp [maskKeys])) (free _ (by simp [maskKeys])) (free _ (by simp [maskKeys]))
  have afterCopy {shape : CShape} (observed : CInputRef (inside (model := model)
      ctx width) shape) (free : maskReadFree refs observed) :
      loaded.read observed = store.read observed :=
    (Store.read_applyOp_of_not_mem_storageKeys masked (copyModulus refs) observed
      (free refs.activeWidth.key (by simp [maskKeys]))).trans (afterMask observed free)
  have readySample : loaded.read localSample = .bits (PackedSample.storedBits draw) :=
    (afterCopy localSample separated.maskSample).trans storedSample
  have readyZero : (loaded.read localShared.zero).toNat = 0 :=
    (congrArg CShape.Value.toNat (afterCopy refs.zero separated.maskZero)).trans zero
  have readyLatch : (loaded.read latch).toBool = false :=
    (congrArg CShape.Value.toBool (afterCopy latch separated.maskLatch)).trans empty
  have readyModulus : (loaded.read localShared.modulus).toNat = N := by
    have copied : loaded.read localShared.modulus = masked.read refs.modulus :=
      Store.read_applyOp_output masked (copyModulus refs)
    rw [copied, afterMask refs.modulus separated.maskModulus, storedModulus]
  have readyMask : (loaded.read (mask modulus)).toNat = 2 ^ modulusBits N - 1 := by
    have preserved := Store.read_applyOp_of_not_mem_storageKeys masked (copyModulus refs)
      (mask modulus) separated.copyMask
    rw [preserved]
    have readModulus : (store.read refs.modulus).toNat = N := storedModulus
    apply (Mask.step_mask (model := model) refs separated.maskSeparated store zero
      (by rw [readModulus]; exact fits)).trans
    change 2 ^ Nat.clog 2 (store.read refs.modulus).toNat - 1 = 2 ^ Nat.clog 2 N - 1
    rw [readModulus]
  let scannedStore := (scannedStep (model := model) modulus sample loaded).1
  have choice := scan_first_original (model := model) localSample (mask modulus)
    localShared localScratch separated.scan separated.scanMask loaded draw readyMask
    readySample readyZero readyModulus readyLatch
  have scannedModulus : (scannedStore.read localShared.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (fold_read_other (model := model) localSample
      (mask modulus) localShared localScratch proposals localShared.modulus
      separated.scan.modulusFree loaded)).trans readyModulus
  have scannedZero : (scannedStore.read localShared.zero).toNat = 0 :=
    (congrArg CShape.Value.toNat (fold_read_other (model := model) localSample
      (mask modulus) localShared localScratch proposals localShared.zero separated.scan.zeroFree
      loaded)).trans readyZero
  exact Decision.samplerDecision_capacity_components input fits
    (split extra (modulusBits N) residueProposalCount draw).2
    (liftWrite (model := model) output width) scannedStore choice scannedModulus scannedZero

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
