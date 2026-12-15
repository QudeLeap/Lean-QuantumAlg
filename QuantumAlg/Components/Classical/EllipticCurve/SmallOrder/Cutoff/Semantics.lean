/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Complete execution of the stored-order cutoff

The two native comparison instructions return their actual paths. Lexical
allocation leaves the entire caller Store unchanged except for the output
bit. Every quantum-reference block, persistent service value, and prior
history is retained, without a normalization assumption.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {capacity : Nat}

/-- Both native outputs are recorded in execution order. -/
def decisionStep (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx × (decision (model := model) order bound output).Path :=
  let first := BitWord.instructionStep (execution := model) (compareOp order bound output) store
  let last := BitWord.instructionStep (execution := model) (complementOp output) first.1
  (last.1, (first.2, last.2))

/-- Both paid instructions preserve the complete quantum-reference state. -/
lemma decision_execute (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    {environment : model.Environment} (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (decision (model := model) order bound output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := decisionStep (model := model) order bound output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  simp only [decision, decisionStep, Circuit.execute_seq, BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The complete Store changes only at the decision bit, even when that bit aliases an input. -/
lemma decisionStep_store (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (store : Store ctx) :
    (decisionStep (model := model) order bound output store).1 =
      store.write output (.bit (decide ((store.read order).toNat ≤
        (store.read (ConstantWord.targetRead bound)).toNat))) := by
  apply Store.store_eq_write_of_read_frame
  · have comparison := Store.read_applyOp_output store (compareOp order bound output)
    have complemented := Store.read_applyOp_output
      (store.applyOp (compareOp order bound output)) (complementOp output)
    change (store.applyOp (compareOp order bound output)).read (flagRead output) =
      .bit (decide ((store.read (ConstantWord.targetRead bound)).toNat <
        (store.read order).toNat)) at comparison
    change (decisionStep (model := model) order bound output store).1.read
      (flagRead output) = _
    refine complemented.trans ?_
    change Resource.BitOpcode.eval .not
      ((store.applyOp (compareOp order bound output)).read (flagRead output)) = _
    rw [comparison]
    change CShape.Value.bit
      (!decide ((store.read (ConstantWord.targetRead bound)).toNat < (store.read order).toNat)) = _
    by_cases less : (store.read (ConstantWord.targetRead bound)).toNat < (store.read order).toNat
    · have notLe := Nat.not_le.mpr less
      simp only [less, notLe, decide_true, decide_false, Bool.not_true]
    · have below := Nat.le_of_not_gt less
      simp only [less, below, decide_true, decide_false, Bool.not_false]
  · intro shape other different
    exact (Store.read_applyOp_of_not_mem_storageKeys
      (store.applyOp (compareOp order bound output)) (complementOp output)
      (.storage other) (by
        simpa only [complementOp, ClassicalOp.outputRef, CInputRef.storageKeys,
          List.mem_singleton] using different)).trans
      (Store.read_applyOp_of_not_mem_storageKeys store (compareOp order bound output)
        (.storage other) (by
          simpa only [compareOp, ClassicalOp.outputRef, CInputRef.storageKeys,
            List.mem_singleton] using different))

/-- The actual bound-loading path precedes the actual two-instruction path. -/
def bodyStep (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx × (body (model := model) order bound output).Path :=
  let loaded := ConstantWord.foldStep (model := model) bound
    (List.ofFn (ConstantWord.constantBits (capacity + 1) (scanBound capacity))) store
  let compared := decisionStep (model := model) order bound output loaded.1
  (compared.1, (loaded.2, compared.2))

/-- Constant loading and comparison act on the same complete state and chronological history. -/
lemma body_execute (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit)
    {environment : model.Environment} (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (body (model := model) order bound output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := bodyStep (model := model) order bound output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment)
    (ConstantWord.circuit (model := model) bound (scanBound capacity))
    (decision (model := model) order bound output)
    (fun before =>
      let loaded := ConstantWord.foldStep (model := model) bound
        (List.ofFn (ConstantWord.constantBits (capacity + 1) (scanBound capacity))) before.1
      ((loaded.1, before.2), loaded.2))
    (fun before =>
      let compared := decisionStep (model := model) order bound output before.1
      ((compared.1, before.2), compared.2)) ?_ ?_ Reference state).trans ?_
  · intro reference history _ input
    exact (ConstantWord.constantWord_fold_execute (model := model) bound _ reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ input
    exact (decision_execute (model := model) order bound output reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma head_key_mem {kind : ProblemKind} {inner : RuntimeCtx kind}
    {shape : CShape} {shapes : List CShape} (cells : Cells inner (shape :: shapes)) :
    cells.head.ref.key ∈ cells.keys := by
  cases cells
  exact List.mem_cons_self

/-- The allocated program returns the exact decision and restores every other caller cell. -/
lemma into_actualRecord (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) {environment : model.Environment} :
    ∃ step : Store ctx → Store ctx × (into (model := model) order output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) order output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := step entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx, (step before).1 =
        before.write output (.bit (decide ((before.read order).toNat ≤ scanBound capacity))) := by
  apply withCells_actualStoreRecord_post (environment := environment) (model := model) ctx
    (scratchShapes capacity)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells.head.ref (transport.liftWrite output))
    (fun source target => target =
      source.write output (.bit (decide ((source.read order).toNat ≤ scanBound capacity))))
  intro inner cells _ transport separated
  refine ⟨bodyStep _ _ _, body_execute _ _ _, ?_⟩
  intro source before reads
  let loaded := ConstantWord.foldStep (model := model) cells.head.ref
    (List.ofFn (ConstantWord.constantBits (capacity + 1) (scanBound capacity))) before
  have loadedReads : transport.ReadsAs source loaded.1 := by
    intro shape input
    refine (ConstantWord.constantWord_fold_read_other (model := model) cells.head.ref _
      (transport.liftInput input) ?_ before).trans (reads input)
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
      (head_key_mem cells) input
  have loadedBound : (loaded.1.read (ConstantWord.targetRead cells.head.ref)).toNat =
      scanBound capacity := by
    exact (ConstantWord.constantWord_read (model := model) cells.head.ref
      (scanBound capacity) before).trans (Nat.mod_eq_of_lt (scanBound_lt_wordModulus capacity))
  refine ⟨source.write output
    (.bit (decide ((source.read order).toNat ≤ scanBound capacity))), rfl, ?_⟩
  change transport.ReadsAs _
    (decisionStep (model := model) (transport.liftInput order) cells.head.ref
      (transport.liftWrite output) loaded.1).1
  rw [decisionStep_store, loadedBound, loadedReads order]
  exact transport.workspaceTransport_readsAs_write loadedReads output _

/-- The record comes from the actual allocated interpreter equation. -/
def step (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) {environment : model.Environment} :
    Store ctx → Store ctx × (into (model := model) order output).Path :=
  Classical.choose (into_actualRecord (environment := environment) order output)

/-- The actual result accepts the boundary itself and rejects the first larger order. -/
lemma step_store (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) {environment : model.Environment} (before : Store ctx) :
    (step (environment := environment) order output before).1 =
      before.write output (.bit (decide ((before.read order).toNat ≤ scanBound capacity))) :=
  (Classical.choose_spec (into_actualRecord (environment := environment) order output)).2 before

/-- The full actual execution preserves arbitrary quantum-reference correlations and history. -/
lemma into_execute (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) {environment : model.Environment} (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) order output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := step (environment := environment) order output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (into_actualRecord (environment := environment) order output)).1
    Reference state

/-- Within capacity, the paid decision is exactly the prescribed affine cutoff in the width. -/
lemma step_read_cutoff (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) {environment : model.Environment} (before : Store ctx)
    (bounded : (before.read order).toNat ≤ 2 ^ capacity) :
    (step (environment := environment) order output before).1.read (flagRead output) =
      .bit (decide ((before.read order).toNat ≤ cutoff capacity)) := by
  rw [step_store]
  refine (Store.read_write_same before output _).trans (congrArg CShape.Value.bit ?_)
  have same := order_le_scanBound_iff capacity (before.read order).toNat bounded
  by_cases small : (before.read order).toNat ≤ scanBound capacity
  · simp only [small, same.mp small, decide_true]
  · have above : ¬ (before.read order).toNat ≤ cutoff capacity := fun accepted =>
      small (same.mpr accepted)
    simp only [small, above, decide_false]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff
