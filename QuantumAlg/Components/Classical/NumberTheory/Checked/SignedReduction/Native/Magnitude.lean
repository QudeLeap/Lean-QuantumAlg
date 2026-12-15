/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Classification
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-!
# Actual conditional signed-coefficient magnitude

The stored sign bit selects the original copy-only or copy, complement,
increment instruction sequence. The raw input is read before the first
write; no initial output value or input/output separation is required.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The first actual instruction reads the original coefficient into the work word. -/
def magnitudeCopyOp (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) :
    ClassicalOp (.unsignedWord (signedWidth width)) (.unsignedWord (signedWidth width)) ctx ctx :=
  .wordUnary .copy (signedWidth width) ctx raw work

/-- A proof helper for the two literal magnitude children. -/
private def magnitudeChoice {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width)))
    (value : CShape.Value .bit) : Circuit model ctx ctx :=
  if value.toBool then
    .seq (BitWord.instruction (execution := model) (magnitudeCopyOp raw work))
      (.seq (BitWord.instruction (execution := model) (signUnaryOp .complement work))
        (BitWord.instruction (execution := model) (signUnaryOp .increment work)))
  else BitWord.instruction (execution := model) (magnitudeCopyOp raw work)

/-- The native path records precisely the selected sequence. -/
private def magnitudeChoiceStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width)))
    (value : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (magnitudeChoice (model := model) raw work value).Path :=
  match value with
  | .bit false => BitWord.instructionStep (execution := model) (magnitudeCopyOp raw work) store
  | .bit true =>
      let first := BitWord.instructionStep (execution := model) (magnitudeCopyOp raw work) store
      let second := BitWord.instructionStep (execution := model) (signUnaryOp .complement work)
        first.1
      let third := BitWord.instructionStep (execution := model) (signUnaryOp .increment work)
        second.1
      (third.1, (first.2, (second.2, third.2)))

/-- The branch selector is the actual retained stored sign bit. -/
def signedMagnitude {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width)))
    (negative : CInputRef ctx .bit) : Circuit model ctx ctx :=
  .ifBit negative
    (.seq (BitWord.instruction (execution := model) (magnitudeCopyOp raw work))
      (.seq (BitWord.instruction (execution := model) (signUnaryOp .complement work))
        (BitWord.instruction (execution := model) (signUnaryOp .increment work))))
    (BitWord.instruction (execution := model) (magnitudeCopyOp raw work))

/-- Complete actual selected store and classical branch history. -/
def signedMagnitudeStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width)))
    (negative : CInputRef ctx .bit) (store : Store ctx) :
    Store ctx × (signedMagnitude (model := model) raw work negative).Path :=
  match store.read negative with
  | .bit true =>
      let chosen := magnitudeChoiceStep (model := model) raw work (.bit true) store
      (chosen.1, Sum.inl chosen.2)
  | .bit false =>
      let chosen := magnitudeChoiceStep (model := model) raw work (.bit false) store
      (chosen.1, Sum.inr chosen.2)

/-- Each literal magnitude child preserves complete quantum blocks and the original history. -/
private lemma magnitudeChoice_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (value : CShape.Value .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (magnitudeChoice (model := model) raw work value).execute environment Reference state =
      state.mapClassical (fun entry =>
      ((magnitudeChoiceStep (model := model) raw work value entry.1).1,
        (entry.2.1, (entry.2.2, (magnitudeChoiceStep (model := model) raw work value
          entry.1).2)))) := by
  cases value with
  | bit value =>
      cases value
      · change (BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).execute
          environment Reference state = _
        exact (BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
          (magnitudeCopyOp raw work) state).trans
            (ExecutionState.executionState_mapClassical_congr _ rfl)
      · change (Circuit.seq
          (BitWord.instruction (execution := model) (magnitudeCopyOp raw work))
          (.seq (BitWord.instruction (execution := model) (signUnaryOp .complement work))
            (BitWord.instruction (execution := model) (signUnaryOp .increment work)))).execute
              environment Reference state = _
        simp only [Circuit.execute_seq, BitWord.bitWord_instruction_execute, State.mapHistory,
          ExecutionState.executionState_mapClassical_comp, Function.comp_def]
        exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual stored-bit branch preserves the full reference-correlated execution state. -/
lemma signedMagnitude_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (signedMagnitude (model := model) raw work negative).execute environment Reference state =
      state.mapClassical (fun entry =>
      ((signedMagnitudeStep (model := model) raw work negative entry.1).1,
        (entry.2.1, (entry.2.2, (signedMagnitudeStep (model := model) raw work negative
          entry.1).2)))) := by
  let whenTrue := magnitudeChoice (model := model) raw work (.bit true)
  let whenFalse := magnitudeChoice (model := model) raw work (.bit false)
  let firstStep := fun before : Store ctx × model.HiddenState =>
    let chosen := magnitudeChoiceStep (model := model) raw work (.bit true) before.1
    ((chosen.1, before.2), chosen.2)
  let secondStep := fun before : Store ctx × model.HiddenState =>
    let chosen := magnitudeChoiceStep (model := model) raw work (.bit false) before.1
    ((chosen.1, before.2), chosen.2)
  refine (Circuit.execute_ifBit_mapClassical (environment := environment) negative
    whenTrue whenFalse firstStep secondStep ?_ ?_ Reference state).trans ?_
  · intro reference history _ initial
    exact (magnitudeChoice_execute (model := model) raw work (.bit true)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (magnitudeChoice_execute (model := model) raw work (.bit false)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases selected : entry.1.read negative with
    | bit choice =>
      cases choice <;>
        simp only [signedMagnitudeStep, selected, CShape.Value.toBool,
          Circuit.conditionalClassicalStep, firstStep, secondStep] <;> rfl

/-- The actual sum-tagged record preserves the same chosen full Store. -/
private lemma signedMagnitudeStep_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (store : Store ctx) :
    (signedMagnitudeStep (model := model) raw work negative store).1 =
      (magnitudeChoiceStep (model := model) raw work (store.read negative) store).1 := by
  cases selected : store.read negative with
  | bit choice =>
    cases choice <;> simp only [signedMagnitudeStep, selected]

/-- The selected exact fixed-width arithmetic, without a sign-correctness assumption. -/
def magnitudeWord (raw : CShape.Word (signedWidth width)) (negative : Bool) :
    CShape.Word (signedWidth width) :=
  if negative then Resource.WordUnaryOpcode.eval .increment (signedWidth width)
    (Resource.WordUnaryOpcode.eval .complement (signedWidth width) raw) else raw

/-- The actual chosen output equals its exact fixed-width word for arbitrary original stores. -/
private lemma magnitudeChoice_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (value : CShape.Value .bit)
    (store : Store ctx) :
    (magnitudeChoiceStep (model := model) raw work value store).1.read (signedRead work) =
      magnitudeWord (store.read raw) value.toBool := by
  have copied : (store.applyOp (magnitudeCopyOp raw work)).read (signedRead work) =
      store.read raw := Store.read_applyOp_output store (magnitudeCopyOp raw work)
  cases value with
  | bit value =>
      cases value
      · exact copied
      · let entered := store.applyOp (magnitudeCopyOp raw work)
        let complemented := entered.applyOp (signUnaryOp .complement work)
        have complementValue : complemented.read (signedRead work) =
            Resource.WordUnaryOpcode.eval .complement (signedWidth width)
              (entered.read (signedRead work)) :=
          Store.read_applyOp_output entered (signUnaryOp .complement work)
        have incrementValue : (complemented.applyOp (signUnaryOp .increment work)).read
            (signedRead work) = Resource.WordUnaryOpcode.eval .increment (signedWidth width)
              (complemented.read (signedRead work)) :=
          Store.read_applyOp_output complemented (signUnaryOp .increment work)
        change (complemented.applyOp (signUnaryOp .increment work)).read (signedRead work) = _
        rw [incrementValue, complementValue, copied]
        rfl

/-- Correct classification yields the original mathematical magnitude. -/
lemma magnitudeWord_original_toNat (raw : CShape.Word (signedWidth width)) :
    (magnitudeWord raw (rawIsNegative raw)).toNat = rawMagnitude raw := by
  unfold magnitudeWord rawMagnitude
  by_cases negative : rawIsNegative raw = true
  · simp only [negative, ite_true]
    exact complementIncrement_toNat raw (rawIsNegative_true_toNat_pos raw negative)
  · simp only [negative, Bool.false_eq_true, ite_false]

/-- The actual selector yields the original magnitude after its preceding classification. -/
lemma signedMagnitude_original_value {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (store : Store ctx)
    (classified : (store.read negative).toBool = rawIsNegative (store.read raw)) :
    ((signedMagnitudeStep (model := model) raw work negative store).1.read (signedRead
      work)).toNat =
      rawMagnitude (store.read raw) := by
  rw [signedMagnitudeStep_store, magnitudeChoice_value, classified, magnitudeWord_original_toNat]

/-- Every actual branch preserves all reads outside its one work-word destination. -/
private lemma magnitudeChoice_read_other {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (value : CShape.Value .bit)
    {shape : CShape} (other : CInputRef ctx shape) (separate : work.key ∉ other.storageKeys)
    (store : Store ctx) :
    (magnitudeChoiceStep (model := model) raw work value store).1.read other = store.read other
      := by
  cases value with
  | bit value =>
      cases value
      · exact Store.read_applyOp_of_not_mem_storageKeys _
          (magnitudeCopyOp raw work) other separate
      · change (((store.applyOp (magnitudeCopyOp raw work)).applyOp
          (signUnaryOp .complement work)).applyOp (signUnaryOp .increment work)).read other = _
        rw [Store.read_applyOp_of_not_mem_storageKeys _
          (signUnaryOp .increment work) other separate,
          Store.read_applyOp_of_not_mem_storageKeys _
            (signUnaryOp .complement work) other separate,
          Store.read_applyOp_of_not_mem_storageKeys _ (magnitudeCopyOp raw work) other separate]

/-- The stored sign and all caller reads remain available after magnitude selection. -/
lemma signedMagnitude_read_other {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    {shape : CShape} (other : CInputRef ctx shape) (separate : work.key ∉ other.storageKeys)
    (store : Store ctx) :
    (signedMagnitudeStep (model := model) raw work negative store).1.read other = store.read
      other := by
  rw [signedMagnitudeStep_store]
  exact magnitudeChoice_read_other raw work (store.read negative) other separate store

/-- The actual negative-magnitude arm is the left branch of the fixed selector. -/
def magnitudeBranchNegative {left right : Type} : left ⊕ right → Bool
  | .inl _ => true
  | .inr _ => false

/-- Independent original copy-only or copy, complement, increment event sequence. -/
def signedMagnitudeEvents (model : ExecutionModel) [BitWord.Selected model] (width : Nat)
  (negative : Bool) :
    List (Resource.Event model) :=
  if negative then
    [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (signedWidth width))),
      .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .complement (signedWidth width))),
      .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .increment (signedWidth width)))]
  else [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (signedWidth width)))]

/-- The actual selected path emits precisely the original magnitude instructions. -/
lemma signedMagnitude_eventTrace {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).eventTrace path =
      signedMagnitudeEvents model width (magnitudeBranchNegative path) := by
  cases path with
  | inl path =>
    change ((BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).Path ×
      ((BitWord.instruction (execution := model) (signUnaryOp .complement work)).Path ×
        (BitWord.instruction (execution := model) (signUnaryOp .increment work)).Path)) at path
    change ((BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).eventTrace
      path.1 ++ ((BitWord.instruction (execution := model)
        (signUnaryOp .complement work)).eventTrace path.2.1 ++
          (BitWord.instruction (execution := model) (signUnaryOp .increment work)).eventTrace
            path.2.2)) = _
    rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace,
      BitWord.bitWord_instruction_eventTrace]
    rfl
  | inr path =>
    change (BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).Path at path
    change (BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).eventTrace
      path = _
    rw [BitWord.bitWord_instruction_eventTrace]
    rfl

/-- The resource pool is obtained from the same selected true event trace. -/
lemma signedMagnitude_resourcePool {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).resourcePool path =
      ResourcePool.ofList (signedMagnitudeEvents model width (magnitudeBranchNegative path)) :=
  congrArg ResourcePool.ofList (signedMagnitude_eventTrace raw work negative path)

/-- Arbitrary native durations charge the selected sequential operations exactly. -/
lemma signedMagnitude_durationDepth {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (duration : Resource.Event model → Nat)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).depth duration path =
      ((signedMagnitudeEvents model width (magnitudeBranchNegative path)).map duration).sum := by
  cases path with
  | inl path =>
    change ((BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).Path ×
      ((BitWord.instruction (execution := model) (signUnaryOp .complement work)).Path ×
        (BitWord.instruction (execution := model) (signUnaryOp .increment work)).Path)) at path
    rcases path with ⟨first, second, third⟩
    change (Circuit.seq (BitWord.instruction (execution := model) (magnitudeCopyOp raw work))
      (.seq (BitWord.instruction (execution := model) (signUnaryOp .complement work))
        (BitWord.instruction (execution := model) (signUnaryOp .increment work)))).depth
          duration (first, (second, third)) = _
    simp only [Circuit.depth_seq, BitWord.bitWord_instruction_depth]
    rfl
  | inr path =>
    change (BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).Path at path
    change (BitWord.instruction (execution := model) (magnitudeCopyOp raw work)).depth
      duration path = _
    rw [BitWord.bitWord_instruction_depth]
    rfl

/-- The original branch has depth three on a negative sign and one otherwise. -/
lemma signedMagnitude_depth {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).depth (fun _ => 1) path =
      if (magnitudeBranchNegative path) then 3 else 1 := by
  cases path <;> rfl

/-- Both magnitude branches retain exactly the actual resident context. -/
lemma signedMagnitude_resident {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).peakResidentSpace path =
      ctx.residentSpace := by
  cases path with
  | inl path =>
    change SpacePool.max ctx.residentSpace (SpacePool.max ctx.residentSpace
      (SpacePool.max ctx.residentSpace 0)) = _
    simp only [SpacePool.max_zero, SpacePool.max_self]
  | inr path =>
    change SpacePool.max ctx.residentSpace 0 = _
    exact SpacePool.max_zero _

/-- Both magnitude branches retain exactly the actual auxiliary context. -/
lemma signedMagnitude_auxiliary {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CInputRef ctx .bit)
    (path : (signedMagnitude (model := model) raw work negative).Path) :
    (signedMagnitude (model := model) raw work negative).peakAuxiliarySpace path =
      ctx.auxiliarySpace := by
  cases path with
  | inl path =>
    change SpacePool.max ctx.auxiliarySpace (SpacePool.max ctx.auxiliarySpace
      (SpacePool.max ctx.auxiliarySpace 0)) = _
    simp only [SpacePool.max_zero, SpacePool.max_self]
  | inr path =>
    change SpacePool.max ctx.auxiliarySpace 0 = _
    exact SpacePool.max_zero _

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
