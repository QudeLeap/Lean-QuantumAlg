/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Placement
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Dispatch.Semantics

/-!
# Actual complete classical addition with stored p and a

The original five fixed classical cases consume the actual classifier reads.
Real classifier allocation frames every caller read, including its p-word and
a-word. The original p guard implies one exact caller result write, while
full CQ execution continues to quantify every input Store, including invalid
p words. Its existential target is the actual restricted returned Store.
No CurveSpec selects code, and no caller a-separation, canonical input or
prime-modulus premise is added. Quantum point addition remains the separate
general affine path; this owner concerns classical small-order/table work.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {width : Nat}

/-- The same five total raw results use the actual original curve-coefficient word. -/
def additionCaseValue (spec : ModulusSpec width) (a : CShape.Word width) (selected : Case)
    (left right : CShape.Value (PointShape width)) : CShape.Value (PointShape width) :=
  match selected with
  | .leftInfinity => right
  | .rightInfinity => left
  | .vertical => .ellipticCurvePoint true 0 0
  | .doubling => doublingOutputValue spec a (CShape.unpackEllipticCurvePoint width left)
  | .generic => Add.Native.genericOutputValue spec (CShape.unpackEllipticCurvePoint width left)
      (CShape.unpackEllipticCurvePoint width right)

/-- Actual nominal tags and raw coordinate comparisons select the original complete case. -/
def additionOutputValue (spec : ModulusSpec width) (a : CShape.Word width)
    (left right : CShape.Value (PointShape width)) : CShape.Value (PointShape width) :=
  additionCaseValue spec a (classifyValues left right) left right

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Every fixed original arm contributes its actual Store, service state and native path. -/
def additionArmRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width)) :
    ∀ selected, Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (additionArm (model := model) modulus curveA classifier output selected).Path
  | .leftInfinity => Circuit.preserveHiddenRecord (fun store =>
      (repackStore (classifierRead classifier.rightRaw) output store,
        (BitWord.instructionStep (execution := model)
          (repackOp (classifierRead classifier.rightRaw) output) store).2))
  | .rightInfinity => Circuit.preserveHiddenRecord (fun store =>
      (repackStore (classifierRead classifier.leftRaw) output store,
        (BitWord.instructionStep (execution := model)
          (repackOp (classifierRead classifier.leftRaw) output) store).2))
  | .vertical => Circuit.preserveHiddenRecord (infinityStep (environment := environment) output)
  | .doubling => doublingIntoStep (model := model) (environment := environment) spec modulus
      curveA (classifierRead classifier.leftRaw) output
  | .generic => genericIntoStep (model := model) (environment := environment) spec modulus
      (classifierRead classifier.leftRaw) (classifierRead classifier.rightRaw) output

/-- Each actual arm retains arbitrary reference blocks, hidden state and complete prior history. -/
lemma additionArm_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width)) (selected : Case) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (additionArm (model := model) modulus curveA classifier output selected).execute environment
      Reference state = state.mapClassical (fun entry =>
        let result := additionArmRecord (model := model) (environment := environment) spec modulus
          curveA classifier output selected (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  cases selected with
  | leftInfinity =>
      refine (repackRawInto_execute _ _ Reference state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | rightInfinity =>
      refine (repackRawInto_execute _ _ Reference state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | vertical =>
      refine (infinityInto_execute output Reference state).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | doubling =>
      exact doublingInto_execute (model := model) (environment := environment) spec modulus
        curveA (classifierRead classifier.leftRaw) output Reference state
  | generic =>
      exact genericInto_execute (model := model) (environment := environment) spec modulus
        (classifierRead classifier.leftRaw) (classifierRead classifier.rightRaw) output
        Reference state

/-- Actual classifier snapshots and the actual p guard determine the sole selected arm update. -/
lemma additionArmRecord_ready_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width)) (selected : Case) (store : Store ctx)
    (hidden : model.HiddenState) (left right : CShape.Value (PointShape width))
    (ready : classifier.Ready store left right)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (additionArmRecord (model := model) (environment := environment) spec modulus curveA classifier
      output selected (store, hidden)).1.1 =
        store.write output (additionCaseValue spec (store.read curveA) selected left right) := by
  cases selected with
  | leftInfinity =>
      change store.write output (CShape.packEllipticCurvePoint width
        (store.read (classifierRead classifier.rightRaw))) = _
      rw [ready.rightRaw, CShape.packEllipticCurvePoint_unpackEllipticCurvePoint]
      rfl
  | rightInfinity =>
      change store.write output (CShape.packEllipticCurvePoint width
        (store.read (classifierRead classifier.leftRaw))) = _
      rw [ready.leftRaw, CShape.packEllipticCurvePoint_unpackEllipticCurvePoint]
      rfl
  | vertical => exact infinityStep_store output store
  | doubling =>
      change (doublingIntoStep (model := model) (environment := environment) spec modulus curveA
        (classifierRead classifier.leftRaw) output (store, hidden)).1.1 = _
      rw [doublingIntoStep_store (model := model) (environment := environment) spec modulus
        curveA (classifierRead classifier.leftRaw) output store hidden represents, ready.leftRaw]
      rfl
  | generic =>
      change (genericIntoStep (model := model) (environment := environment) spec modulus
        (classifierRead classifier.leftRaw) (classifierRead classifier.rightRaw) output
        (store, hidden)).1.1 = _
      rw [genericIntoStep_store (model := model) (environment := environment) spec modulus
        (classifierRead classifier.leftRaw) (classifierRead classifier.rightRaw) output store
        hidden represents, ready.leftRaw, ready.rightRaw]
      rfl

/-- Real classification and release retain the caller p/a reads and return one guarded write. -/
lemma addInto_completeRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (addInto (model := model) modulus curveA left right output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (addInto (model := model) modulus curveA left right output).execute environment Reference
          state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (before.1.read (classifierRead modulus)).toNat = spec.modulus →
        (record before).1.1 = before.1.write output
          (additionOutputValue spec (before.1.read curveA) (before.1.read left)
            (before.1.read right)) := by
  apply withClassification_actualRecord_post (environment := environment) left right
    (fun classifier transport => dispatch classifier (additionArm (model := model)
      (transport.liftWrite modulus) (transport.liftInput curveA) classifier
      (transport.liftWrite output)))
    (fun source target => (source.read (classifierRead modulus)).toNat = spec.modulus →
      target = source.write output (additionOutputValue spec (source.read curveA)
        (source.read left) (source.read right)))
  intro inner classifier transport
  refine ⟨dispatchRecord classifier
      (additionArm (model := model) (transport.liftWrite modulus) (transport.liftInput curveA)
        classifier (transport.liftWrite output))
      (additionArmRecord (model := model) (environment := environment) spec
        (transport.liftWrite modulus) (transport.liftInput curveA) classifier
        (transport.liftWrite output)),
    dispatch_execute classifier _ _
      (additionArm_execute (model := model) (environment := environment) spec
        (transport.liftWrite modulus) (transport.liftInput curveA) classifier
        (transport.liftWrite output)), ?_⟩
  intro source before reads ready
  let after := (dispatchRecord classifier
    (additionArm (model := model) (transport.liftWrite modulus) (transport.liftInput curveA)
      classifier (transport.liftWrite output))
    (additionArmRecord (model := model) (environment := environment) spec
      (transport.liftWrite modulus) (transport.liftInput curveA) classifier
      (transport.liftWrite output)) before).1.1
  refine ⟨transport.restrict after, ?_, transport.workspaceTransport_restrict_readsAs _⟩
  intro represents
  have actualModulus :
      (before.1.read (classifierRead (transport.liftWrite modulus))).toNat = spec.modulus := by
    change (before.1.read (transport.liftInput (classifierRead modulus))).toNat = spec.modulus
    rw [reads (classifierRead modulus)]
    exact represents
  have returned : transport.ReadsAs
      (source.write output (additionOutputValue spec (source.read curveA)
        (source.read left) (source.read right))) after := by
    dsimp only [after]
    rw [dispatchRecord_ready_store _ _ _ _ _ _ ready,
      additionArmRecord_ready_store (model := model) (environment := environment) spec
        (transport.liftWrite modulus) (transport.liftInput curveA) classifier
        (transport.liftWrite output) (classifyValues (source.read left) (source.read right))
        before.1 before.2 (source.read left) (source.read right) ready actualModulus,
      reads curveA]
    exact Transport.workspaceTransport_readsAs_write transport reads output
      (additionOutputValue spec (source.read curveA) (source.read left) (source.read right))
  exact (transport.workspaceTransport_readsAs_restrict_iff).mp returned

/-- The mathematical modulus selects a record; the actual program still takes only live refs. -/
def addIntoStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (addInto (model := model) modulus curveA left right output).Path :=
  Classical.choose (addInto_completeRecord (environment := environment) spec modulus curveA left
    right output)

/-- The same actual full caller record preserves every reference block and prior history. -/
lemma addInto_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (addInto (model := model) modulus curveA left right output).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := addIntoStep (environment := environment) spec modulus curveA left right
          output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (addInto_completeRecord (environment := environment) spec modulus curveA
    left right output)).1 Reference state

/-- Only the caller result changes under its original stored-p guard, with no free a premise. -/
lemma addIntoStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (addIntoStep (environment := environment) spec modulus curveA left right output
      (store, hidden)).1.1 = store.write output
        (additionOutputValue spec (store.read curveA) (store.read left) (store.read right)) :=
  (Classical.choose_spec (addInto_completeRecord (environment := environment) spec modulus curveA
    left right output)).2 (store, hidden) represents

/-- Every structural read outside the actual caller destination is retained without a change. -/
lemma addInto_preserves_read (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : output.key ∉ observed.storageKeys) :
    (addIntoStep (environment := environment) spec modulus curveA left right output
      (store, hidden)).1.1.read observed = store.read observed := by
  rw [addIntoStep_store (model := model) (environment := environment) spec modulus curveA left
    right output store hidden represents]
  exact Store.read_write_of_not_mem_storageKeys store output _ observed separate

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
