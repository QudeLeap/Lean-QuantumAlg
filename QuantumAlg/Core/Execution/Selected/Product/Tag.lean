/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Util.FinPow.BinaryBasis
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Tuple.Basic

/-! # Read-only tags for a product-parameter selector -/

namespace QuantumAlg.Circuit.ProductTag

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- The actual read records a choice and both stored arms leave the caller unchanged. -/
def bit (input : CInputRef ctx .bit) : Circuit model ctx ctx allowAllocation :=
  .ifBit input (.id ctx) (.id ctx)

def bitPath (input : CInputRef ctx .bit) :
    (bit (model := model) (allowAllocation := allowAllocation) input).Path ≃ Bool where
  toFun
    | .inl _ => true
    | .inr _ => false
  invFun value := if value then .inl () else .inr ()
  left_inv path := by rcases path with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  right_inv value := by cases value <;> rfl

private abbrev bitRecord (input : CInputRef ctx .bit) (store : Store ctx) :=
  (bitPath (model := model) (allowAllocation := allowAllocation) input).symm
    (store.read input).toBool

/-- Tagging keeps the complete Store, service, prior history, and Reference block. -/
lemma bit_execute (input : CInputRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (bit (allowAllocation := allowAllocation) input).execute environment Reference state =
      state.mapClassical (fun entry =>
        (entry.1, (entry.2.1, (entry.2.2, bitRecord input entry.1)))) := by
  let idle : Circuit model ctx ctx allowAllocation := .id ctx
  have idleEquation (reference : Register) {H : Type} [Fintype H]
      (current : State ctx reference (model.HiddenState × H)) :=
    Circuit.execute_id_mapClassical (allowAllocation := allowAllocation) environment
      reference current
  refine (Circuit.execute_ifBitStoreRecord input idle idle environment
    (fun store => (store, ())) (fun store => (store, ())) ?_ ?_ Reference state).trans ?_
  · intro reference history _ current
    exact (idleEquation reference current).trans
      (ExecutionState.executionState_mapClassical_congr_decision current _ _ (fun _ => rfl) _ _)
  · intro reference history _ current
    exact (idleEquation reference current).trans
      (ExecutionState.executionState_mapClassical_congr_decision current _ _ (fun _ => rfl) _ _)
  · exact ExecutionState.executionState_mapClassical_congr_decision state _ _
      (fun entry => by
        cases read : (entry.1.read input).toBool <;>
          simp [Circuit.ifBitStoreRecord, bitRecord, bitPath, idle, read] <;> rfl) _ _

lemma bit_eventTrace (input : CInputRef ctx .bit)
    (path : (bit (model := model) (allowAllocation := allowAllocation) input).Path) :
    (bit input).eventTrace path = [] := by
  rcases path with _ | _ <;> rfl

lemma bit_depth (input : CInputRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (bit (model := model) (allowAllocation := allowAllocation) input).Path) :
    (bit input).depth duration path = 0 := by
  rcases path with _ | _ <;> rfl

lemma bit_resident (input : CInputRef ctx .bit)
    (path : (bit (model := model) (allowAllocation := allowAllocation) input).Path) :
    (bit input).peakResidentSpace path = ctx.residentSpace := by
  rcases path with path | path <;> exact Circuit.peakResidentSpace_id path

lemma bit_auxiliary (input : CInputRef ctx .bit)
    (path : (bit (model := model) (allowAllocation := allowAllocation) input).Path) :
    (bit input).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  rcases path with path | path <;> exact Circuit.peakAuxiliarySpace_id path

/-- The tags are ordered and all stored identity arms count toward size. -/
def bits : (count : Nat) → (Fin count → CInputRef ctx .bit) →
    Circuit model ctx ctx allowAllocation
  | 0, _ => .id ctx
  | count + 1, inputs => .seq (bit (inputs 0)) (bits count fun index => inputs index.succ)

/-- The chronological tag path bijectively records its total bit assignment. -/
def bitsPath : (count : Nat) → (inputs : Fin count → CInputRef ctx .bit) →
    (bits (model := model) (allowAllocation := allowAllocation) count inputs).Path ≃
      (Fin count → Bool)
  | 0, _ =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun path => by cases path; rfl
      right_inv := fun assignment => funext fun index => Fin.elim0 index }
  | count + 1, inputs =>
    ((bitPath (inputs 0)).prodCongr (bitsPath count fun index => inputs index.succ)).trans
      (Fin.consEquiv (fun _ : Fin (count + 1) => Bool))

private abbrev bitsRecord {count : Nat} (inputs : Fin count → CInputRef ctx .bit)
    (store : Store ctx) :=
  (bitsPath (model := model) (allowAllocation := allowAllocation) count inputs).symm
    (fun index => (store.read (inputs index)).toBool)

lemma bits_execute (count : Nat) (inputs : Fin count → CInputRef ctx .bit)
    (environment : model.Environment) :
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      (bits (allowAllocation := allowAllocation) count inputs).execute environment Reference state =
        state.mapClassical (fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, bitsRecord inputs entry.1)))) := by
  induction count with
  | zero =>
    intro reference history _ state
    refine (Circuit.execute_id_mapClassical (allowAllocation := allowAllocation)
      environment reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr_decision state _ _ (fun _ => rfl) _ _
  | succ count ih =>
    intro reference history _ state
    let tail : Fin count → CInputRef ctx .bit := fun index => inputs index.succ
    let first : Circuit model ctx ctx allowAllocation := bit (inputs 0)
    let rest : Circuit model ctx ctx allowAllocation := bits count tail
    refine (Circuit.execute_seq_mapClassical environment first rest
      (fun entry => (entry, bitRecord (inputs 0) entry.1))
      (fun entry => (entry, bitsRecord tail entry.1))
      (fun reference {_} _ current => bit_execute (inputs 0) environment reference current)
      (fun reference {_} _ current => ih tail reference current) reference state).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl

lemma bits_size (count : Nat) (inputs : Fin count → CInputRef ctx .bit) :
    (bits (model := model) (allowAllocation := allowAllocation) count inputs).size =
      1 + 4 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change 1 + 3 + (bits count (fun index => inputs index.succ)).size = _
    rw [ih, Nat.mul_succ]
    omega

lemma bits_eventTrace (count : Nat) (inputs : Fin count → CInputRef ctx .bit)
    (path : (bits (model := model) (allowAllocation := allowAllocation) count inputs).Path) :
    (bits count inputs).eventTrace path = [] := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change (bit (inputs 0)).eventTrace path.1 ++
      (bits count (fun index => inputs index.succ)).eventTrace path.2 = _
    simp only [bit_eventTrace, ih, List.nil_append]

lemma bits_depth (count : Nat) (inputs : Fin count → CInputRef ctx .bit)
    (duration : Resource.Event model → Nat)
    (path : (bits (model := model) (allowAllocation := allowAllocation) count inputs).Path) :
    (bits count inputs).depth duration path = 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    change (bit (inputs 0)).depth duration path.1 +
      (bits count (fun index => inputs index.succ)).depth duration path.2 = _
    rw [bit_depth, ih]

lemma bits_resident (count : Nat) (inputs : Fin count → CInputRef ctx .bit)
    (path : (bits (model := model) (allowAllocation := allowAllocation) count inputs).Path) :
    (bits count inputs).peakResidentSpace path = ctx.residentSpace := by
  induction count with
  | zero => exact Circuit.peakResidentSpace_id path
  | succ count ih =>
    let tail : Fin count → CInputRef ctx .bit := fun index => inputs index.succ
    let first : Circuit model ctx ctx allowAllocation := bit (inputs 0)
    let rest : Circuit model ctx ctx allowAllocation := bits count tail
    exact (Circuit.peakResidentSpace_seq first rest path).trans
      ((congrArg₂ SpacePool.max (bit_resident (inputs 0) path.1) (ih tail path.2)).trans
        (SpacePool.max_self _))

lemma bits_auxiliary (count : Nat) (inputs : Fin count → CInputRef ctx .bit)
    (path : (bits (model := model) (allowAllocation := allowAllocation) count inputs).Path) :
    (bits count inputs).peakAuxiliarySpace path = ctx.auxiliarySpace := by
  induction count with
  | zero => exact Circuit.peakAuxiliarySpace_id path
  | succ count ih =>
    let tail : Fin count → CInputRef ctx .bit := fun index => inputs index.succ
    let first : Circuit model ctx ctx allowAllocation := bit (inputs 0)
    let rest : Circuit model ctx ctx allowAllocation := bits count tail
    exact (Circuit.peakAuxiliarySpace_seq first rest path).trans
      ((congrArg₂ SpacePool.max (bit_auxiliary (inputs 0) path.1) (ih tail path.2)).trans
        (SpacePool.max_self _))

abbrev Parameter (width : Nat) : CShape :=
  .product (.unsignedWord width) (.product .bit (.unsignedWord width))

private def trailingInput {width : Nat} (parameter : CInputRef ctx (Parameter width)) :
    Fin (width + 1) → CInputRef ctx .bit :=
  Fin.cons (.first (.second parameter))
    (fun index => .wordBitGet (.second (.second parameter)) index)

/-- The retained Boolean and last word are read before the first-word arm executes. -/
abbrev trailing {width : Nat} (parameter : CInputRef ctx (Parameter width)) :
    Circuit model ctx ctx allowAllocation :=
  bits (width + 1) (trailingInput parameter)

private def wordIndex {width : Nat} : CShape.Value (.unsignedWord width) → Fin (2 ^ width)
  | .unsignedWord value => value

private def boolWord (width : Nat) : (Fin width → Bool) ≃ Fin (2 ^ width) :=
  (Equiv.arrowCongr (Equiv.refl (Fin width)) finTwoEquiv.symm).trans
    (BinaryBasis.bigEndianEquiv width)

private lemma boolWord_read {width : Nat} (input : CInputRef ctx (.unsignedWord width))
    (store : Store ctx) :
    boolWord width (fun index => (store.read (.wordBitGet input index)).toBool) =
      wordIndex (store.read input) := by
  change boolWord width (fun index => ((store.read input).wordBitGet index).toBool) = _
  cases store.read input with
  | unsignedWord raw =>
    apply (BinaryBasis.bigEndianEquiv width).symm.injective
    rw [show boolWord width _ =
      BinaryBasis.bigEndianEquiv width
        (fun index => finTwoEquiv.symm (raw.val.testBit (width - 1 - index.val))) from rfl,
      Equiv.symm_apply_apply]
    funext index
    change _ = (BinaryBasis.bigEndianEquiv width).symm raw index
    have indexEq : width - 1 - index.val = index.rev.val := by
      rw [Fin.val_rev]
      omega
    rw [BinaryBasis.bigEndianEquiv_symm_value, indexEq]

private def trailingPath {width : Nat} (parameter : CInputRef ctx (Parameter width)) :
    (trailing (model := model) (allowAllocation := allowAllocation) parameter).Path ≃
      Bool × Fin (2 ^ width) :=
  ((bitsPath (width + 1) (trailingInput parameter)).trans
    (Fin.consEquiv (fun _ : Fin (width + 1) => Bool)).symm).trans
    ((Equiv.refl Bool).prodCongr (boolWord width))

private abbrev trailingRecord {width : Nat} (parameter : CInputRef ctx (Parameter width))
    (store : Store ctx) :=
  bitsRecord (model := model) (allowAllocation := allowAllocation) (trailingInput parameter)
    store

/-- The actual tag record decodes to the original flag and last word. -/
lemma trailingPath_record {width : Nat} (parameter : CInputRef ctx (Parameter width))
    (store : Store ctx) :
    trailingPath (model := model) (allowAllocation := allowAllocation) parameter
        (trailingRecord parameter store) =
      ((store.read (.first (.second parameter))).toBool,
        wordIndex (store.read (.second (.second parameter)))) := by
  let codePath := bitsPath (model := model) (allowAllocation := allowAllocation)
    (width + 1) (trailingInput parameter)
  let split := (Fin.consEquiv (fun _ : Fin (width + 1) => Bool)).symm
  let words := (Equiv.refl Bool).prodCongr (boolWord width)
  change words (split (codePath (codePath.symm
    (fun index => (store.read (trailingInput parameter index)).toBool)))) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun last => ((store.read (.first (.second parameter))).toBool, last))
    (boolWord_read (.second (.second parameter)) store)

lemma trailing_execute {width : Nat} (parameter : CInputRef ctx (Parameter width))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (trailing (allowAllocation := allowAllocation) parameter).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        (entry.1, (entry.2.1, (entry.2.2, trailingRecord parameter entry.1)))) :=
  bits_execute (width + 1) (trailingInput parameter) environment Reference state

private def productPath {width : Nat} (ChildPath : Fin (2 ^ width) → Type) :
    ((Bool × Fin (2 ^ width)) × (Σ first : Fin (2 ^ width), ChildPath first)) ≃
      (Σ value : CShape.Value (Parameter width), ChildPath (wordIndex value.first)) where
  toFun
    | ((flag, last), ⟨first, path⟩) =>
      ⟨.product (.unsignedWord first) (.product (.bit flag) (.unsignedWord last)), path⟩
  invFun value :=
    ((value.1.second.first.toBool, wordIndex value.1.second.second),
      ⟨wordIndex value.1.first, value.2⟩)
  left_inv := by rintro ⟨⟨flag, last⟩, ⟨first, path⟩⟩; rfl
  right_inv := by
    rintro ⟨value, path⟩
    cases value with
    | product first rest =>
      cases rest with
      | product flag last =>
        cases first
        cases flag
        cases last
        rfl

/-- The old full raw tuple and the complete selected child path are recovered from syntax. -/
def parameterPath {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (ChildPath : Fin (2 ^ width) → Type)
    (selectedPath : selected.Path ≃ Σ first : Fin (2 ^ width), ChildPath first) :
    ((trailing parameter).seq selected).Path ≃
      (Σ value : CShape.Value (Parameter width), ChildPath (wordIndex value.first)) :=
  ((trailingPath parameter).prodCongr selectedPath).trans (productPath ChildPath)

/-- All stored tags count toward size although their selected paths add no event. -/
lemma trailing_size {width : Nat} (parameter : CInputRef ctx (Parameter width)) :
    (trailing (model := model) (allowAllocation := allowAllocation) parameter).size =
      1 + 4 * (width + 1) :=
  bits_size (width + 1) (trailingInput parameter)

lemma trailing_seq_eventTrace {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (path : ((trailing parameter).seq selected).Path) :
    ((trailing parameter).seq selected).eventTrace path = selected.eventTrace path.2 := by
  change (trailing parameter).eventTrace path.1 ++ selected.eventTrace path.2 = _
  exact (congrArg (· ++ selected.eventTrace path.2)
    (bits_eventTrace (width + 1) (trailingInput parameter) path.1)).trans (List.nil_append _)

lemma trailing_seq_resourcePool {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (path : ((trailing parameter).seq selected).Path) :
    ((trailing parameter).seq selected).resourcePool path = selected.resourcePool path.2 := by
  unfold Circuit.resourcePool
  rw [trailing_seq_eventTrace]

lemma trailing_seq_depth {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (duration : Resource.Event model → Nat) (path : ((trailing parameter).seq selected).Path) :
    ((trailing parameter).seq selected).depth duration path =
      selected.depth duration path.2 := by
  let tags : Circuit model ctx ctx allowAllocation := trailing parameter
  calc
    _ = tags.depth duration path.1 + selected.depth duration path.2 :=
      Circuit.depth_seq tags selected duration path.1 path.2
    _ = selected.depth duration path.2 :=
      (congrArg (· + selected.depth duration path.2)
        (bits_depth (width + 1) (trailingInput parameter) duration path.1)).trans (Nat.zero_add _)

lemma trailing_seq_resident {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (path : ((trailing parameter).seq selected).Path) :
    ((trailing parameter).seq selected).peakResidentSpace path =
      selected.peakResidentSpace path.2 := by
  let tags : Circuit model ctx ctx allowAllocation := trailing parameter
  refine (Circuit.peakResidentSpace_seq tags selected path).trans ?_
  exact (congrArg (fun peak => SpacePool.max peak (selected.peakResidentSpace path.2))
    (bits_resident (width + 1) (trailingInput parameter) path.1)).trans
      (SpacePool.max_eq_right (selected.input_residentSpace_le_peak path.2))

lemma trailing_seq_auxiliary {width : Nat} (parameter : CInputRef ctx (Parameter width))
    {post : RuntimeCtx model.kind} (selected : Circuit model ctx post allowAllocation)
    (path : ((trailing parameter).seq selected).Path) :
    ((trailing parameter).seq selected).peakAuxiliarySpace path =
      selected.peakAuxiliarySpace path.2 := by
  let tags : Circuit model ctx ctx allowAllocation := trailing parameter
  refine (Circuit.peakAuxiliarySpace_seq tags selected path).trans ?_
  exact (congrArg (fun peak => SpacePool.max peak (selected.peakAuxiliarySpace path.2))
    (bits_auxiliary (width + 1) (trailingInput parameter) path.1)).trans
      (SpacePool.max_eq_right (selected.input_auxiliarySpace_le_peak path.2))

end

end QuantumAlg.Circuit.ProductTag
